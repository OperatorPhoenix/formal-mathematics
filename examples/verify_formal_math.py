#!/usr/bin/env python3
"""Standalone verification showcase for `formal-mathematics` (`import formal_mathematics as fm`).

Runs cleanly under `python -I -P -B -O` using stdlib + numpy only (`0` torch, `0` sympy, `0` scipy).
"""
from __future__ import annotations

import json
import formal_mathematics as fm
from formal_mathematics.cli import run_self_check


def main() -> int:
    report = run_self_check()
    if report["status"] != "PASS" or report["engines_checked"] != 14:
        raise RuntimeError(f"formal-mathematics self-check failed: {report}")
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
