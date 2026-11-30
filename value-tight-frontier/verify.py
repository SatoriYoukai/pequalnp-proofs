"""Replay seven-input AND/OR/NOT exclusions and matching AND/OR witnesses."""
import argparse
import csv
from functools import lru_cache
import gzip
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import re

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

    # Independently check the full AND/OR/NOT witness and the increasing input table.
    for j, (gate, *inputs) in enumerate(record["gates"], 7):
        insist(gate in ("and", "or", "not"), "netlist gate")
        insist(len(inputs) == (1 if gate == "not" else 2), "netlist arity")
        insist(all(type(i) is int and 0 <= i < j for i in inputs), "netlist operand")
    insist(0 <= record["out"] < upper + 7, "netlist output")
    sample_set = set(samples)
    insist(all(any((r ^ (1 << i)) in sample_set and
                   (table >> r ^ table >> (r ^ (1 << i))) & 1 for r in sample_set)
               for i in range(7)), "sample-essential input")
    for row in range(128):
        expected = bool(table & (1 << row))
        wires = [bool(row & (1 << bit)) for bit in range(7)]
        for gate, a, *rest in record["gates"]:
            if gate == "not":
                wires.append(not wires[a])
            else:
                b = rest[0]
                wires.append(wires[a] and wires[b] if gate == "and" else wires[a] or wires[b])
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

    insist(record["pruning"] in ("basic", "kw-polarity-v1"), "pruning version")
    kw = record["pruning"] == "kw-polarity-v1"

    @lru_cache(maxsize=1024)
    def rectangles(state):
        directions = [separates(w)[0] for w in state]
        hulls = []
        for i, direction in enumerate(directions):
            unique = direction
            for j, other in enumerate(directions):
                if i != j:
                    unique &= ~other
            if not unique:
                continue
            lines = columns = 0
            while unique:
                first_cell = (unique & -unique).bit_length() - 1
                line = first_cell // n
                lines |= 1 << line
                columns |= (unique >> (line * n)) & neg_all
                unique &= ~(neg_all << (line * n))
            if any(lines & line_set and columns & column_set for line_set, column_set in hulls):
                return False
            hulls.append((lines, columns))
        return True

    @lru_cache(maxsize=1024)
    def signs(state):
        options = [(forward, either ^ forward) for forward, either in map(separates, state)]
        seen = {0}
        for forward, reverse in options:
            seen = {cover | oriented for cover in seen for oriented in (forward, reverse)}
            if pair_all in seen:
                return True
        return False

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
        if kw and width == budget + 1 and not rectangles(state):
            return
        if kw and width == budget and directed != pair_all and not signs(state):
            return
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
    rectangles.cache_clear()
    signs.cache_clear()
    separates.cache_clear()
    return sum(map(len, buckets)), checks


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("certificates", nargs="*", type=Path)
    parser.add_argument("--index", type=Path, help="verify every certificate in the supplied manifest")
    args = parser.parse_args()
    if bool(args.certificates) == bool(args.index):
        parser.error("pass certificate paths or --index")
    selected = [(path, None) for path in args.certificates]
    if args.index:
        with args.index.open(encoding="ascii", newline="") as stream:
            for entry in csv.DictReader(stream):
                ident = entry["id"]
                insist(re.fullmatch(r"L-meta-\d+", ident) is not None, "index unit name")
                if entry.get("archive"):
                    relative = Path(entry["archive"])
                    insist(not relative.is_absolute() and ".." not in relative.parts, "archive path")
                    path = args.index.parent / relative
                else:
                    path = args.index.with_name(ident + ".json.gz")
                    if not path.exists():
                        path = args.index.parent / "data" / path.name
                selected.append((path, entry))
        insist(bool(selected), "empty index")
    seen = set()
    for path, entry in selected:
        if entry:
            insist(sha256(path.read_bytes()).hexdigest() == entry["sha256"], "archive digest")
        with gzip.open(path, "rt", encoding="ascii") as stream:
            record = json.load(stream)
        ident = record["id"]
        insist(re.fullmatch(r"L-meta-\d+", ident) is not None and ident not in seen, "unit name")
        seen.add(ident)
        samples = set(record["rows"])
        table = int(record["table"])
        insist(all(any(r ^ (1 << i) in samples and
                       ((table >> r) ^ (table >> (r ^ (1 << i)))) & 1 for r in samples)
                   for i in range(7)), "sample-essential input")
        states, checks = verify(record)
        if entry:
            insist(ident == entry["id"] and table == int(entry["table"]), "index identity")
            computed = len(record["gates"]), states, checks, len(samples)
            fields = "minimum_gate_count", "frontier_states", "replay_obligations", "sample_rows"
            insist(computed == tuple(int(entry[field]) for field in fields), "index totals")
        print(ident, "PASS minimum", len(record["gates"]),
              "rows", len(samples), "listed states", states, "obligations", checks, flush=True)
    print("PASS", len(seen), "certificates", flush=True)


if __name__ == "__main__":
    main()
