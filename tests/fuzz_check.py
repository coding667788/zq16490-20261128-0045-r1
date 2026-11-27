#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""fuzz_check.py -- 小规模穷举对拍。

两部分:
1. report 对拍: 随机生成小日志, 用一份独立编写的朴素求值器(oracle_report)
   与 custodyframe.evaluate + make_report_item 的输出逐项比对。
2. reconcile 对拍: 在小日志上(事件 ID <= 6 个)对候选集做全子集穷举,
   验证 custodyframe.reconcile 给出的争议集大小最小、字典序最小,
   且搁置后历史确实唯一且连续; 同时与"全事件 ID 全局穷举"交叉验证。

用法: python tests/fuzz_check.py [种子数]
"""
import itertools
import json
import pathlib
import random
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

import custodyframe as cf  # noqa: E402

DEPTS = ["D01", "D02", "D03"]
TIMES = ["2026-11-27T09:00:00Z", "2026-11-27T10:00:00Z",
         "2026-11-27T10:00:00Z",  # 故意重复, 制造同秒相撞
         "2026-11-27T11:00:00Z"]


# ------------------------------------------------------------- 随机日志生成

def gen_log(rng):
    n_ev = rng.randint(1, 2)
    n_ids = rng.randint(1, 6)
    evs = ["EV-A", "EV-B"][:n_ev]
    ids = ["E%02d" % i for i in range(n_ids)]
    records = []
    for eid in ids:
        frm = rng.choice([None] + DEPTS)
        to = rng.choice([None] + DEPTS)
        if frm is None and to is None:
            to = rng.choice(DEPTS)
        rec = {"evidence": rng.choice(evs), "event": eid,
               "time": rng.choice(TIMES), "by": rng.choice(DEPTS),
               "from": frm, "to": to}
        if rng.random() < 0.25:
            target = rng.choice(ids)
            if target != eid:
                rec["corrects"] = target
        records.append(rec)
        roll = rng.random()
        if roll < 0.12:                      # 同事件重复(内容一致)
            records.append(dict(rec))
        elif roll < 0.25:                    # 同 ID 内容冲突
            mut = dict(rec)
            mut["to"] = rng.choice(DEPTS)
            records.append(mut)
    rng.shuffle(records)                     # 文件乱序
    for i, rec in enumerate(records, 1):
        rec["seq"] = i
    return records


def load_records(raw_records):
    """借道 load_log, 保证与 CLI 走同一条解析路径。"""
    with tempfile.NamedTemporaryFile("w", suffix=".jsonl", delete=False,
                                     encoding="utf-8") as fh:
        for rec in raw_records:
            fh.write(json.dumps(rec, ensure_ascii=False) + "\n")
        path = fh.name
    records, errors = cf.load_log(path)
    pathlib.Path(path).unlink()
    assert not errors, errors
    return records


# ------------------------------------------------------------- 朴素 oracle

def oracle_report(recs, ev, as_of, known_at):
    """独立重写的 report 求值器, 返回 (status, holder, 规范化问题集合)。"""
    vis = [r for r in recs if r["evidence"] == ev
           and (known_at is None or r["seq"] <= known_at)]

    def scope(t):
        return as_of is None or t <= as_of

    # 版本
    byid = {}
    for r in vis:
        byid.setdefault(r["event"], []).append(r)

    def ckey(r):
        return (r["time"], r["by"], r["frm"], r["to"], r["corrects"])

    bad = set()
    for eid, rs in byid.items():
        if len({ckey(r) for r in rs}) > 1:
            bad.add(eid)
    # 更正
    cmap = {}
    for eid, rs in byid.items():
        if eid not in bad and rs[0]["corrects"] is not None:
            cmap[eid] = rs[0]["corrects"]
    cyc = set()
    for s in cmap:
        path, cur = [], s
        while cur in cmap and cur not in path:
            path.append(cur)
            cur = cmap[cur]
        if cur in path:
            cyc.update(path[path.index(cur):])
    tg = {}
    for c, t in cmap.items():
        tg.setdefault(t, []).append(c)
    br = {t for t, cs in tg.items() if len(cs) > 1 and t in byid}
    excl = set(cyc) | {c for t in br for c in tg[t]}
    sup = set()
    for c, t in cmap.items():
        if c in excl or t in cyc or t not in byid:
            continue
        if min(r["seq"] for r in byid[c]) > min(r["seq"] for r in byid[t]):
            sup.add(t)
    eff = [rs[0] for eid, rs in byid.items()
           if eid not in bad and eid not in sup and eid not in excl]
    # 问题
    probs = []
    for eid in bad:
        t0 = min(r["time"] for r in byid[eid])
        if scope(t0):
            probs.append(("version_conflict", (eid,)))
    if cyc:
        t0 = min(r["time"] for e in cyc for r in byid[e])
        if scope(t0):
            probs.append(("correction_conflict", tuple(sorted(cyc))))
    for t in sorted(br):
        inv = tuple(sorted([t] + tg[t]))
        t0 = min(r["time"] for e in inv for r in byid[e])
        if scope(t0):
            probs.append(("correction_conflict", inv))
    # 配对
    groups = {}
    for r in eff:
        groups.setdefault((r["time"], r["frm"], r["to"]), []).append(r)
    confirmed = []
    for (t, f, to), rs in groups.items():
        bys = {r["by"] for r in rs}
        if f is None:
            ok = to in bys
        elif to is None:
            ok = f in bys
        else:
            ok = f in bys and to in bys
        ids = tuple(sorted({r["event"] for r in rs}))
        if ok:
            confirmed.append((t, f, to, ids))
        elif scope(t):
            probs.append(("unpaired", ids))
    # 链
    holder, und, intake = None, False, 0
    ct = {}
    for g in confirmed:
        if scope(g[0]):
            ct.setdefault(g[0], []).append(g)
    for t in sorted(ct):
        gs = ct[t]
        ins = [g for g in gs if g[1] is None]
        if len(ins) > 1:
            probs.append(("same_second",
                          tuple(sorted(i for g in ins for i in g[3]))))
            und = True
            break
        if ins:
            if intake > 0:
                probs.append(("reintake", ins[0][3]))
            intake += 1
            holder = ins[0][2]
        pend = [g for g in gs if g[1] is not None]
        while pend:
            if holder is None:
                probs.append(("chain_break",
                              tuple(sorted(i for g in pend for i in g[3]))))
                pend = []
                break
            ch = [g for g in pend if g[1] == holder]
            if len(ch) > 1:
                probs.append(("same_second",
                              tuple(sorted(i for g in ch for i in g[3]))))
                und = True
                pend = []
                break
            if not ch:
                probs.append(("chain_break",
                              tuple(sorted(i for g in pend for i in g[3]))))
                holder = None
                pend = []
                break
            g = ch[0]
            pend.remove(g)
            holder = g[2]
        if und:
            break
    if und:
        holder = None
    types = {p[0] for p in probs}
    n_before = sum(1 for r in eff if scope(r["time"]))
    if not vis or (n_before == 0
                   and not (types & {"version_conflict", "correction_conflict"})):
        status, hold = "not_entered", None
    elif types & {"version_conflict", "correction_conflict"}:
        status, hold = "version_conflict", None
    elif und or "same_second" in types:
        status, hold = "conflict", None
    elif holder is None:
        status, hold = "unheld", None
    elif "unpaired" in types:
        status, hold = "unpaired", holder
    else:
        status, hold = "held", holder
    return status, hold, sorted(probs)


def main_side(recs, ev, as_of, known_at):
    res = cf.evaluate([r for r in recs if r["evidence"] == ev],
                      known_at=known_at, as_of=as_of)
    item = cf.make_report_item(ev, res, as_of, known_at)
    probs = sorted((p["type"], tuple(p["events"])) for p in res["problems"])
    return item["status"], item["holder"], probs


def oracle_reconcile(recs):
    """对候选集(缺陷涉及的事件)全子集穷举, 与主程序同一验收标准。"""
    base = cf.evaluate(recs)
    if not base["problems"] and base["intake_count"] >= 1 \
            and base["n_effective"] >= 1:
        return []
    cand = sorted({e for p in base["problems"] for e in p["events"]})
    sol = _brute(recs, cand)
    if sol is None:
        ids = sorted({r["event"] for r in recs})
        if set(cand) != set(ids):
            sol = _brute(recs, ids)
    return sol


def _brute(recs, universe):
    for k in range(len(universe) + 1):
        for combo in itertools.combinations(universe, k):
            if cf.is_clean(recs, set(combo)):
                return list(combo)
    return None


# ------------------------------------------------------------- 对拍主循环

def main():
    rounds = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    rng = random.Random(20261128)
    report_checked = 0
    for round_no in range(rounds):
        raw = gen_log(rng)
        recs = load_records(raw)
        evs = sorted({r["evidence"] for r in recs})
        max_seq = max(r["seq"] for r in recs)
        moments = [cf.parse_time(t) for t in sorted(set(TIMES))]
        knowns = [None, 1, max_seq // 2, max_seq]
        # 1) report 对拍
        for ev in evs:
            for t in moments:
                for n in knowns:
                    want = oracle_report(recs, ev, t, n)
                    got = main_side(recs, ev, t, n)
                    report_checked += 1
                    if got != want:
                        print("MISMATCH report round=%d ev=%s t=%s n=%s"
                              % (round_no, ev, cf.fmt_time(t), n))
                        print("  log : %s" % json.dumps(raw, ensure_ascii=False))
                        print("  got : %s" % (got,))
                        print("  want: %s" % (want,))
                        return 1
        # 2) reconcile 对拍
        out = cf.reconcile(recs)
        for ev in evs:
            sub = [r for r in recs if r["evidence"] == ev]
            want = oracle_reconcile(sub)
            if want is None:
                ok = any(u["evidence"] == ev for u in out["unsolved"])
                got_desc = "unsolved" if ok else out["evidences"].get(ev)
                if not ok:
                    print("MISMATCH reconcile round=%d ev=%s: "
                          "oracle unsolvable, got %s" % (round_no, ev, got_desc))
                    print("  log: %s" % json.dumps(raw, ensure_ascii=False))
                    return 1
            else:
                entry = out["evidences"].get(ev)
                if entry is None or entry["disputed"] != want:
                    print("MISMATCH reconcile round=%d ev=%s: got %s want %s"
                          % (round_no, ev, entry, want))
                    print("  log: %s" % json.dumps(raw, ensure_ascii=False))
                    return 1
                # 验收: 搁置后确实唯一且连续, 且大小最小
                assert cf.is_clean(sub, set(want))
        # 全局 disputed 应等于各证物解的并集
        union = sorted({e for ev in evs
                        for e in out["evidences"].get(ev, {}).get("disputed", [])})
        if out["disputed"] != union:
            print("MISMATCH reconcile union round=%d: %s != %s"
                  % (round_no, out["disputed"], union))
            return 1
    print("OK: %d rounds, %d report evaluations, reconcile cross-checked"
          % (rounds, report_checked))
    return 0


if __name__ == "__main__":
    sys.exit(main())
