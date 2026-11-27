#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""run_fixtures.py -- 逐条运行 fixtures/cases.json 中的用例并与手算期望比对。

用法: python tests/run_fixtures.py
期望输出(fixtures/expected/*.json)是先手工推导、再用程序交叉验证后固化的。
"""
import json
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent


def main():
    cases = json.loads((ROOT / "fixtures" / "cases.json").read_text(encoding="utf-8"))
    failed = 0
    for case in cases:
        args = [sys.executable, "-I", str(ROOT / "custodyframe.py")]
        for a in case["args"]:
            args.append(str(ROOT / "fixtures" / a) if a.endswith(".jsonl") else a)
        proc = subprocess.run(args, capture_output=True, text=True, encoding="utf-8")
        if proc.returncode != 0:
            print("FAIL %s: exit %d\n%s" % (case["name"], proc.returncode, proc.stderr))
            failed += 1
            continue
        got = json.loads(proc.stdout)
        want = json.loads((ROOT / "fixtures" / "expected" / case["expect"])
                          .read_text(encoding="utf-8"))
        if got != want:
            print("FAIL %s:" % case["name"])
            print("  got : %s" % json.dumps(got, ensure_ascii=False, sort_keys=True))
            print("  want: %s" % json.dumps(want, ensure_ascii=False, sort_keys=True))
            failed += 1
        else:
            print("PASS %s" % case["name"])
    print("---")
    print("%d/%d passed" % (len(cases) - failed, len(cases)))
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
