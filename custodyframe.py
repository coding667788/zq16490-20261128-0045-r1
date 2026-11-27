#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""custodyframe -- 离线证物交接链(custody chain)分析工具.

用法:
    python custodyframe.py report LOG --as-of T [--known-at N] [--evidence EV]
    python custodyframe.py reconcile LOG

输入为 UTF-8 JSONL, 每行一条登记记录, 字段:
    evidence  证物 ID (字符串)
    event     事件 ID (字符串)
    time      发生时间 (ISO 8601, 可带时区; 或 Unix 秒)
    seq       录入顺序 (整数, 全局递增)
    by        声明方部门编号
    from      交出部门编号, null 表示初始签收
    to        接收部门编号, null 表示注销/出库
    corrects  可选, 本记录更正的事件 ID

完整语义见 README.md。
"""

import argparse
import itertools
import json
import sys
from collections import defaultdict
from datetime import datetime, timezone

MAX_COMPONENT = 18  # 单个歧义组件候选事件数上限(题目保证)

REQUIRED = ("evidence", "event", "time", "seq", "by", "from", "to")


# ---------------------------------------------------------------- 输入解析

def parse_time(value):
    """把 ISO 8601 字符串或 Unix 秒解析为带时区的 datetime(UTC)。"""
    if isinstance(value, bool):
        raise ValueError("invalid time value")
    if isinstance(value, (int, float)):
        return datetime.fromtimestamp(value, tz=timezone.utc)
    if not isinstance(value, str):
        raise ValueError("invalid time value")
    text = value.strip()
    if text.endswith(("Z", "z")):
        text = text[:-1] + "+00:00"
    dt = datetime.fromisoformat(text)
    if dt.tzinfo is None:
        dt = dt.replace(tzinfo=timezone.utc)
    return dt.astimezone(timezone.utc)


def fmt_time(dt):
    return dt.astimezone(timezone.utc).isoformat().replace("+00:00", "Z")


def load_log(path):
    """读取 JSONL, 返回 (records, errors)。坏行不致命, 收集进 errors。"""
    records, errors = [], []
    with open(path, "r", encoding="utf-8-sig") as fh:
        for lineno, line in enumerate(fh, 1):
            text = line.strip()
            if not text:
                continue
            try:
                obj = json.loads(text)
                if not isinstance(obj, dict):
                    raise ValueError("line is not a JSON object")
                for field in REQUIRED:
                    if field not in obj:
                        raise ValueError("missing field %r" % field)
                for field in ("evidence", "event", "by"):
                    if not isinstance(obj[field], str) or not obj[field]:
                        raise ValueError("field %r must be a non-empty string" % field)
                for field in ("from", "to", "corrects"):
                    val = obj.get(field)
                    if val is not None and not isinstance(val, str):
                        raise ValueError("field %r must be a string or null" % field)
                if not isinstance(obj["seq"], int) or isinstance(obj["seq"], bool):
                    raise ValueError("field 'seq' must be an integer")
                moment = parse_time(obj["time"])
                records.append({
                    "evidence": obj["evidence"],
                    "event": obj["event"],
                    "time": moment,
                    "seq": obj["seq"],
                    "by": obj["by"],
                    "frm": obj["from"],
                    "to": obj["to"],
                    "corrects": obj.get("corrects"),
                    "raw": obj,
                    "line": lineno,
                })
            except (ValueError, KeyError, TypeError) as exc:
                errors.append({"line": lineno, "error": str(exc), "raw": text})
    return records, errors


def _content_key(rec):
    """内容指纹: 除 seq(录入顺序)与行号外的全部字段。同 ID 同内容 = 重复登记。"""
    return (rec["evidence"], rec["event"], rec["time"], rec["by"],
            rec["frm"], rec["to"], rec["corrects"])


# ---------------------------------------------------------------- 核心求值

def evaluate(records, known_at=None, as_of=None, removed=frozenset()):
    """对单件证物的登记记录求值。

    known_at: 只考虑 seq <= known_at 的录入(None = 全部)。
    as_of:    只推演 time <= as_of 的事件(None = 全部)。
    removed:  被搁置(争议中)的事件 ID 集合。

    返回 dict: holder / undetermined / problems / conflict_segments /
    intake_count / n_visible / n_effective / n_effective_before。
    """
    visible = [r for r in records
               if r["event"] not in removed
               and (known_at is None or r["seq"] <= known_at)]
    problems = []

    def in_scope(moment):
        return as_of is None or moment <= as_of

    # 1) 同一 event ID 的版本: 内容一致去重, 内容冲突记 version_conflict
    by_id = defaultdict(list)
    for r in visible:
        by_id[r["event"]].append(r)
    versions = {}
    for eid, recs in by_id.items():
        groups = {}
        for r in recs:
            groups.setdefault(_content_key(r), []).append(r)
        versions[eid] = list(groups.values())
    conflicted = set()
    for eid in sorted(versions):
        vlist = versions[eid]
        if len(vlist) > 1:
            conflicted.add(eid)
            first = min(r["time"] for r in by_id[eid])
            if in_scope(first):
                problems.append({
                    "type": "version_conflict",
                    "events": [eid],
                    "time": fmt_time(first),
                    "detail": "event id %s has %d conflicting versions"
                              % (eid, len(vlist)),
                    "records": [v[0]["raw"] for v in vlist],
                })

    # 2) 更正链: corrects 指向的登记被后录入的更正替代
    cmap = {}  # corrector -> target
    for eid, vlist in versions.items():
        if eid in conflicted:
            continue
        target = vlist[0][0]["corrects"]
        if target is not None:
            cmap[eid] = target
    # 环检测
    cyclic = set()
    for start in cmap:
        path, cur = [], start
        while cur in cmap and cur not in path:
            path.append(cur)
            cur = cmap[cur]
        if cur in path:
            cyclic.update(path[path.index(cur):])
    # 分叉检测: 同一目标被多条互不相干的更正指向(目标不可见时按悬空更正处理)
    targets = defaultdict(list)
    for c, t in cmap.items():
        targets[t].append(c)
    branched = {t for t, cs in targets.items() if len(cs) > 1 and t in by_id}
    excluded = set(cyclic)
    for t in branched:
        excluded.update(targets[t])
    if cyclic:
        involved = sorted(cyclic)
        first = min(r["time"] for e in involved for r in by_id[e])
        if in_scope(first):
            problems.append({
                "type": "correction_conflict",
                "events": involved,
                "time": fmt_time(first),
                "detail": "correction cycle",
            })
    for t in sorted(branched):
        involved = sorted([t] + targets[t])
        first = min(r["time"] for e in involved for r in by_id[e])
        if in_scope(first):
            problems.append({
                "type": "correction_conflict",
                "events": involved,
                "time": fmt_time(first),
                "detail": "multiple corrections for event %s" % t,
            })
    # 替代关系: 更正必须比原登记更晚录入
    superseded = set()
    for c, t in cmap.items():
        if c in excluded or t not in by_id or t in cyclic:
            continue
        seq_c = min(r["seq"] for r in by_id[c])
        seq_t = min(r["seq"] for r in by_id[t])
        if seq_c > seq_t:
            superseded.add(t)

    # 3) 有效事件 = 未被替代、无版本冲突、不在更正异常中的记录
    effective = []
    for eid, vlist in versions.items():
        if eid in conflicted or eid in superseded or eid in excluded:
            continue
        effective.append(min(vlist[0], key=lambda r: (r["seq"], r["line"])))

    # 4) 配对: 同一 (time, from, to) 的声明需双方署名齐备才算确认
    groups = defaultdict(list)
    for r in effective:
        groups[(r["time"], r["frm"], r["to"])].append(r)
    confirmed = []
    for (moment, frm, to), recs in groups.items():
        declarants = {r["by"] for r in recs}
        ids = sorted({r["event"] for r in recs})
        if frm is None:            # 初始签收: 接收方声明即可
            ok = to in declarants
        elif to is None:           # 注销/出库: 交出方声明即可
            ok = frm in declarants
        else:                      # 交接: 双方声明一致
            ok = frm in declarants and to in declarants
        if ok:
            confirmed.append({"time": moment, "frm": frm, "to": to, "ids": ids})
        elif in_scope(moment):
            problems.append({
                "type": "unpaired",
                "events": ids,
                "time": fmt_time(moment),
                "detail": "declaration not countersigned (from=%s to=%s)"
                          % (frm, to),
            })

    # 5) 链式推演: 从初始签收开始, 同一秒内必须能唯一串起
    holder = None
    intake_count = 0
    undetermined = False
    conflict_segments = []
    by_time = defaultdict(list)
    for g in confirmed:
        if in_scope(g["time"]):
            by_time[g["time"]].append(g)
    for moment in sorted(by_time):
        gs = by_time[moment]
        intakes = [g for g in gs if g["frm"] is None]
        if len(intakes) > 1:
            ids = sorted(i for g in intakes for i in g["ids"])
            problems.append({
                "type": "same_second",
                "events": ids,
                "time": fmt_time(moment),
                "detail": "multiple intakes at the same second",
            })
            conflict_segments.append({"time": fmt_time(moment), "candidates": ids})
            undetermined = True
            break
        if intakes:
            if intake_count > 0:
                problems.append({
                    "type": "reintake",
                    "events": intakes[0]["ids"],
                    "time": fmt_time(moment),
                    "detail": "custody restarted by a later intake",
                })
            intake_count += 1
            holder = intakes[0]["to"]
        pending = [dict(g) for g in gs if g["frm"] is not None]
        while pending:
            if holder is None:
                ids = sorted(i for g in pending for i in g["ids"])
                problems.append({
                    "type": "chain_break",
                    "events": ids,
                    "time": fmt_time(moment),
                    "detail": "handover without a current holder",
                })
                pending = []
                break
            choices = [g for g in pending if g["frm"] == holder]
            if len(choices) > 1:
                ids = sorted(i for g in choices for i in g["ids"])
                problems.append({
                    "type": "same_second",
                    "events": ids,
                    "time": fmt_time(moment),
                    "detail": "same-second handovers cannot be uniquely ordered",
                })
                conflict_segments.append({"time": fmt_time(moment), "candidates": ids})
                undetermined = True
                pending = []
                break
            if not choices:
                ids = sorted(i for g in pending for i in g["ids"])
                problems.append({
                    "type": "chain_break",
                    "events": ids,
                    "time": fmt_time(moment),
                    "detail": "handover from %s but current holder is %s"
                              % (pending[0]["frm"], holder),
                })
                holder = None
                pending = []
                break
            g = choices[0]
            pending.remove(g)
            holder = g["to"]
        if undetermined:
            break
    if undetermined:
        holder = None

    problems.sort(key=lambda p: (p["time"], p["type"], p["events"]))
    return {
        "holder": holder,
        "undetermined": undetermined,
        "problems": problems,
        "conflict_segments": conflict_segments,
        "intake_count": intake_count,
        "n_visible": len(visible),
        "n_effective": len(effective),
        "n_effective_before": sum(1 for r in effective if in_scope(r["time"])),
    }


def is_clean(records, removed=frozenset()):
    """reconcile 的验收标准: 剩余历史唯一且连续。

    无任何问题记录, 至少一次初始签收, 至少一条有效事件。
    """
    res = evaluate(records, removed=removed)
    return (not res["problems"]) and res["intake_count"] >= 1 \
        and res["n_effective"] >= 1


# ---------------------------------------------------------------- report

def make_report_item(evidence, res, as_of, known_at):
    types = {p["type"] for p in res["problems"]}
    if res["n_visible"] == 0 or (
            res["n_effective_before"] == 0
            and not (types & {"version_conflict", "correction_conflict"})):
        status, holder = "not_entered", None        # 尚未录入
    elif types & {"version_conflict", "correction_conflict"}:
        status, holder = "version_conflict", None   # 链上出现不同版本
    elif res["undetermined"] or "same_second" in types:
        status, holder = "conflict", None           # 同秒相撞, 无法唯一串起
    elif res["holder"] is None:
        status, holder = "unheld", None             # 实际无人持有
    elif "unpaired" in types:
        status, holder = "unpaired", res["holder"]  # 署名不配对
    else:
        status, holder = "held", res["holder"]
    return {
        "evidence": evidence,
        "status": status,
        "holder": holder,
        "as_of": fmt_time(as_of),
        "known_at": known_at,
        "problems": res["problems"],
        "conflict_segments": res["conflict_segments"],
    }


# ---------------------------------------------------------------- reconcile

def _search_minimal(records, candidates):
    """按 (子集大小, 升序事件 ID 字典序) 枚举 candidates 的子集,
    返回第一个使历史唯一且连续的子集。"""
    checked = 0
    for k in range(len(candidates) + 1):
        for combo in itertools.combinations(candidates, k):
            checked += 1
            if is_clean(records, set(combo)):
                return list(combo), checked
    return None, checked


def reconcile(records):
    by_ev = defaultdict(list)
    for r in records:
        by_ev[r["evidence"]].append(r)
    evidences = {}
    unsolved = []
    disputed_all = set()
    for ev in sorted(by_ev):
        recs = by_ev[ev]
        ids = sorted({r["event"] for r in recs})
        base = evaluate(recs)
        if not base["problems"] and base["intake_count"] >= 1 \
                and base["n_effective"] >= 1:
            evidences[ev] = {"result": "clean", "disputed": [],
                             "final_holder": base["holder"]}
            continue
        # 候选事件 = 参与了某个缺陷的事件(题目保证 <= MAX_COMPONENT)
        candidates = sorted({e for p in base["problems"] for e in p["events"]})
        checked = 0
        solution = None
        if len(candidates) <= MAX_COMPONENT:
            solution, checked = _search_minimal(recs, candidates)
        # 候选集解不出时, 若该证物全部事件也不超过上限, 退化为全量枚举
        if solution is None and set(candidates) != set(ids) \
                and len(ids) <= MAX_COMPONENT:
            sol2, chk2 = _search_minimal(recs, ids)
            checked += chk2
            if sol2 is not None:
                solution = sol2
        if solution is None:
            unsolved.append({
                "evidence": ev,
                "reason": "no subset of the candidate events makes the "
                          "remaining history unique and continuous",
                "proof": {
                    "candidates": candidates,
                    "all_event_ids": ids,
                    "subsets_checked": checked,
                    "defects": base["problems"],
                    "records": [r["raw"] for r in sorted(
                        recs, key=lambda r: (r["event"], r["seq"]))
                        if r["event"] in set(candidates)],
                },
            })
        else:
            disputed_all.update(solution)
            after = evaluate(recs, removed=set(solution))
            evidences[ev] = {"result": "resolved", "disputed": solution,
                             "final_holder": after["holder"]}
    return {"disputed": sorted(disputed_all),
            "evidences": evidences,
            "unsolved": unsolved}


# ---------------------------------------------------------------- CLI

def main(argv=None):
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
        sys.stderr.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(
        prog="custodyframe",
        description="离线证物交接链分析 (详见 README.md)")
    sub = parser.add_subparsers(dest="command", required=True)
    pr = sub.add_parser("report", help="查询指定时刻的责任人")
    pr.add_argument("log", help="JSONL 登记文件")
    pr.add_argument("--as-of", required=True, help="观察时刻, ISO 8601")
    pr.add_argument("--known-at", type=int, default=None,
                    help="录入顺序上限, 只考虑 seq <= N 的登记")
    pr.add_argument("--evidence", default=None, help="只查一件证物")
    pc = sub.add_parser("reconcile", help="求最少争议事件集合")
    pc.add_argument("log", help="JSONL 登记文件")
    args = parser.parse_args(argv)

    try:
        records, errors = load_log(args.log)
    except OSError as exc:
        print("custodyframe: cannot read %s: %s" % (args.log, exc),
              file=sys.stderr)
        return 1

    if args.command == "report":
        try:
            as_of = parse_time(args.as_of)
        except ValueError as exc:
            print("custodyframe: bad --as-of: %s" % exc, file=sys.stderr)
            return 2
        by_ev = defaultdict(list)
        for r in records:
            by_ev[r["evidence"]].append(r)
        evs = [args.evidence] if args.evidence is not None else sorted(by_ev)
        items = []
        for ev in evs:
            res = evaluate(by_ev.get(ev, []),
                           known_at=args.known_at, as_of=as_of)
            items.append(make_report_item(ev, res, as_of, args.known_at))
        out = items[0] if args.evidence is not None else {"results": items}
        if errors:
            out["input_errors"] = errors
    else:
        out = reconcile(records)
        if errors:
            out["input_errors"] = errors
    json.dump(out, sys.stdout, ensure_ascii=False, indent=2)
    sys.stdout.write("\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
