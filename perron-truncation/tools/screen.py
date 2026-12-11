#!/usr/bin/env python3
"""Reproduce the numbers in SCREENING.md.

Inputs (produced by the desk CLI, one query per desk):
  cat-goldbach.json    <- goldbach_cli.py catalogue-status --problem goldbach
  cat-erdos.json       <- ... --problem erdos
  cat-twin-primes.json <- ... --problem twin-primes
  gb-open.json         <- goldbach_cli.py tasks --problem goldbach --limit 600 --full-statement
  erdos2.json          <- ... --problem erdos --limit 600 --full-statement
  tp2.json             <- ... --problem twin-primes --limit 40 --full-statement

Usage:  python screen.py [--data DIR] [--tau-limit 3000000]
"""

import argparse
import collections
import json
import os
import sys

DESKS = ["goldbach", "erdos", "twin-primes"]
ANALYTIC = [
    "Real.log", "riemannZeta", "LFunction", "completedLFunction",
    "Filter.Tendsto", "MeasureTheory", "∫", "Complex", "Polynomial", "ℝ", "Real.",
]


def load(path):
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return None


def sec1_inventory(data):
    print("== 1. desk inventory (catalogue-status)")
    print(f"{'desk':<14}{'gaps':>8}{'proved':>8}{'unproved':>10}")
    for desk in DESKS:
        d = load(os.path.join(data, f"cat-{desk}.json"))
        if not d:
            print(f"{desk:<14}{'n/a':>8}")
            continue
        gs = d.get("gaps") or []
        pr = sum(1 for g in gs if g.get("proved"))
        print(f"{desk:<14}{len(gs):>8}{pr:>8}{len(gs) - pr:>10}")


def sec2_fingerprints(data):
    print("\n== 2. statement fingerprints (sha256) across desks")
    by = collections.defaultdict(list)
    for desk in DESKS:
        d = load(os.path.join(data, f"cat-{desk}.json"))
        if not d:
            continue
        for g in d.get("gaps") or []:
            by[g["statement_sha256"]].append((desk, g["id"], bool(g.get("proved"))))
    collisions = [k for k, v in by.items() if len(v) > 1]
    mixed = [k for k, v in by.items()
             if any(x[2] for x in v) and any(not x[2] for x in v)]
    print(f"groups: {len(by)}   shared by >1 task: {len(collisions)}   "
          f"proved+unproved: {len(mixed)}")
    for k in mixed[:10]:
        print("  ", k[:16], by[k])


def sec3_chars(data):
    print("\n== 3. DirichletCharacter tasks on the goldbach desk")
    d = load(os.path.join(data, "gb-open.json"))
    if not d:
        return
    ts = d["tasks"]
    chars = [t for t in ts if "DirichletCharacter" in (t.get("statement") or "")]
    clean = [t for t in chars
             if not any(k in (t.get("statement") or "") for k in ANALYTIC)]
    print(f"open tasks: {len(ts)}   with characters: {len(chars)}   "
          f"without analytic component: {len(clean)}")
    for t in clean[:10]:
        print("  ", t["id"], t.get("points"))


def sec4_erdos(data):
    print("\n== 4. purely arithmetic Erdős tasks")
    d = load(os.path.join(data, "erdos2.json"))
    if not d:
        return
    ts = d["tasks"]
    pure = [t for t in ts
            if not any(k in (t.get("statement") or "") for k in ANALYTIC)]
    print(f"open tasks: {len(ts)}   purely arithmetic: {len(pure)}")
    for t in sorted(pure, key=lambda t: len(t["statement"]))[:10]:
        print(f"   len={len(t['statement']):4d}  {t['id']}")


def sec5_p647(limit):
    print(f"\n== 5. Erdős p647: search for a witness n > 24 up to {limit}")
    tau = [0] * (limit + 1)
    for i in range(1, limit + 1):
        for j in range(i, limit + 1, i):
            tau[j] += 1
    cur = -1
    valid = []
    for n in range(1, limit + 1):
        cur = max(cur, (n - 1) + tau[n - 1])
        if n > 24 and cur <= n + 2:
            valid.append(n)
    print(f"valid n: {len(valid)}  {valid[:12]}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--data", default="data")
    ap.add_argument("--tau-limit", type=int, default=3000000)
    a = ap.parse_args()
    sec1_inventory(a.data)
    sec2_fingerprints(a.data)
    sec3_chars(a.data)
    sec4_erdos(a.data)
    sec5_p647(a.tau_limit)
    print("\ndone.")


if __name__ == "__main__":
    sys.exit(main())
