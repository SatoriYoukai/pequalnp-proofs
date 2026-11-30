"""Replay seven-input AND/OR/NOT exclusions and matching AND/OR witnesses."""
import argparse
from collections import Counter
import csv
from functools import lru_cache
import gzip
from itertools import combinations
import json
from pathlib import Path
import re
from time import perf_counter, process_time

HERE = Path(__file__).resolve().parent


def insist(condition, detail):
    if not condition:
        raise ValueError(detail)


def verify(record):
    table = int(record["table"])
    samples = record["rows"]
    upper = len(record["gates"])
    buckets = [set(map(tuple, group)) for group in record["states"]]
    insist(0 < table < (1 << 128) - 1, "truth table range")
    insist(len(samples) > 1 and samples == sorted(set(samples)), "row order")
    insist(min(samples) >= 0 and max(samples) < 128, "row range")
    insist(len(buckets) == upper, "gate budget coverage")

    # An independent row-at-a-time simulation checks the constructive witness.
    for j, (gate, a, b) in enumerate(record["gates"], 7):
        insist(gate in ("and", "or") and 0 <= a < j and 0 <= b < j, "netlist gate")
    insist(0 <= record["out"] < upper + 7, "netlist output")
    for row in range(128):
        expected = bool(table & (1 << row))
        wires = [bool(row & (1 << bit)) for bit in range(7)]
        for gate, a, b in record["gates"]:
            wires.append((wires[a] and wires[b]) if gate == "and" else (wires[a] or wires[b]))
        insist(wires[record["out"]] == expected, ("upper mismatch", row))
        for i in range(7):
            insist(not expected or bool(table & (1 << (row | (1 << i)))),
                   ("not increasing", row, i))

    # Pair incidence uses a rectangular bit matrix (positive rows by negative
    # rows), formed independently of the search's opponent-order convention.
    goal = sum(1 << i for i, r in enumerate(samples) if table & (1 << r))
    full = (1 << len(samples)) - 1
    negatives = [i for i in range(len(samples)) if not goal & (1 << i)]
    positives = [i for i in range(len(samples)) if goal & (1 << i)]
    insist(negatives and positives, "constant sample")
    n = len(negatives)
    m = len(positives)
    neg_all = (1 << n) - 1
    pair_all = (1 << (m * n)) - 1
    replicate = pair_all // neg_all

    @lru_cache(maxsize=16384)
    def separates(wire):
        neg = sum((wire >> i & 1) << j for j, i in enumerate(negatives))
        pos = sum((wire >> i & 1) << (j * n) for j, i in enumerate(positives)) * neg_all
        expanded_neg = neg * replicate
        return pos & ~expanded_neg, pos ^ expanded_neg

    checks = 0

    def account(budget, width, directed, bidirectional, lazy_state):
        nonlocal checks
        checks += 1
        if width > budget + 1:
            return
        coverage = directed if width == budget + 1 else bidirectional
        if coverage != pair_all:
            return
        state = tuple(sorted(lazy_state()))
        insist(state != (goal,), ("reachable output", budget, state))
        insist(state in buckets[budget], ("missing frontier", budget, state))

    roots = [sum((row >> coord & 1) << i for i, row in enumerate(samples)) for coord in range(7)]
    for width in range(8):
        for group in combinations(roots, width):
            ab = ba = 0
            for wire in group:
                d, b = separates(wire)
                ab |= d
                ba |= b
            for budget in range(upper):
                account(budget, width, ab, ba, lambda: group)

    for budget, group in enumerate(buckets):
        insist(len(group) == len(record["states"][budget]), "repeated state")
        for state in group:
            width = len(state)
            insist(0 < width <= budget + 1 and state == tuple(sorted(set(state))), "state format")
            insist(all(0 < wire < full for wire in state), "state wire range")
            insist(state != (goal,), ("listed terminal", budget))
            if budget == 0:
                continue
            available = set(state)
            slack = budget + 1 - width
            child_budget = budget - 1
            coverages = [separates(wire) for wire in state]

            # Select one or two gate operands, compute the new wire, and allow
            # either retention or last use independently for each operand.
            for size in (1, 2):
                if size == 1 and not slack:
                    continue
                for operands in combinations(range(width), size):
                    a = state[operands[0]]
                    if size == 1:
                        results = (full ^ a,)
                    else:
                        b = state[operands[1]]
                        results = (a & b, a | b)
                    results = [v for v in results if v not in available and 0 < v < full]
                    if not results:
                        continue
                    others = tuple(state[i] for i in range(width) if i not in operands)
                    kept_ab = kept_ba = 0
                    for j, (x, y) in enumerate(coverages):
                        if j not in operands:
                            kept_ab |= x
                            kept_ba |= y
                    for new in results:
                        ab, ba = separates(new)
                        ab |= kept_ab
                        ba |= kept_ba
                        # The child keeps all untouched wires, the output of
                        # the gate, and an arbitrary subset of its operands.
                        for retain in range(min(size, slack + size - 2) + 1):
                            for kept in combinations(operands, retain):
                                d, b = ab, ba
                                for i in kept:
                                    x, y = coverages[i]
                                    d |= x
                                    b |= y
                                account(child_budget, len(others) + 1 + retain, d, b,
                                        lambda: others + (new,) + tuple(state[i] for i in kept))
    separates.cache_clear()
    return sum(map(len, buckets)), checks


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("ids", nargs="*", help="optional unit IDs to replay")
    args = parser.parse_args()
    index = list(csv.DictReader((HERE / "index.csv").open(encoding="ascii", newline="")))
    known_ids = {row["id"] for row in index}
    insist(len(known_ids) == len(index), "duplicate unit")
    insist(set(args.ids) <= known_ids, "unknown unit")
    table_set = set()
    totals = Counter()
    states = checks = 0
    wall, cpu = perf_counter(), process_time()
    for row in index:
        ident = row["id"]
        if args.ids and ident not in args.ids:
            continue
        insist(re.fullmatch(r"L-meta-\d+", ident) is not None, "unit name")
        with gzip.open(HERE / "data" / (ident + ".json.gz"), "rt", encoding="ascii") as stream:
            record = json.load(stream)
        table = int(record["table"])
        insist(record["id"] == ident and record["table"] == row["decimal_truth_table"]
               and table not in table_set, "record identity")
        nstates, nchecks = verify(record)
        upper = len(record["gates"])
        insist((upper, nstates, len(record["rows"])) == tuple(
            int(row[key]) for key in ("minimum_gate_count", "frontier_states", "sample_rows")),
            "index mismatch")
        totals[upper] += 1
        states += nstates
        checks += nchecks
        table_set.add(table)
        print(f"{ident} size {upper} states {nstates} obligations {nchecks}", flush=True)
        del record
    print(f"PASS rows={sum(totals.values())} by_minimum={dict(sorted(totals.items()))} "
          f"states={states} obligations={checks} "
          f"cpu_s={process_time()-cpu:.2f} wall_s={perf_counter()-wall:.2f}", flush=True)


if __name__ == "__main__":
    main()
