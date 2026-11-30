#!/usr/bin/env python3
"""Verify circuit lifts; optionally check the pinned Lean source texts."""
import argparse
import hashlib
import json
from pathlib import Path
import re


def require(pred, explanation):
    if not pred:
        raise ValueError(explanation)


def bit(table, index):
    return (table >> index) & 1


def gather(word, indices):
    return sum(bit(word, i) << j for j, i in enumerate(indices))


def scatter(word, positions):
    return sum(bit(word, j) << i for j, i in enumerate(positions))


def circuit_output(gates, output, row, n=7):
    values = [bit(row, i) for i in range(n)]
    for op, operands in gates:
        require(len(operands) <= 2 and all(0 <= i < len(values) for i in operands),
                "Gate must read at most two earlier wires.")
        args = [values[i] for i in operands]
        if op == "and":
            values.append(int(all(args)))
        elif op == "or":
            values.append(int(any(args)))
        else:
            require(op == "not", f"Unsupported operator {op}")
            values.append(1 - (args[0] if args else 0))
    require(0 <= output < len(values), "Output must name a wire.")
    return values[output]


def verify(case):
    unit = case["unit"]
    full = case["target"]
    frozen = case["frozen"]
    kept = [i for i in range(7) if i != frozen]
    core = case["core"]
    gate = case["gate"]
    require(gate in ("and", "or"), f"{unit}: wrong added gate operation.")
    and_gate = gate == "and"
    require(case["neutral"] == int(and_gate), f"{unit}: wrong neutral input.")
    require(any(bit(full, row) != bit(full, row ^ (1 << frozen)) for row in range(128)),
            f"{unit}: frozen input must be essential.")
    require(bit(core, 0) != bit(core, 63), f"{unit}: restricted function must be nonconstant.")
    dual = case["from_dual"]
    permutation = case["dual_permutation"] if dual else case["permutation"]
    require(sorted(permutation) == list(range(6)), f"{unit}: invalid input permutation.")

    for row in range(64):
        lift_index = scatter(row, kept) | (case["neutral"] << frozen)
        require(bit(full, lift_index) == bit(core, row), f"{unit}: restriction at row {row}.")
        value = 1 - bit(core, 63 - row) if dual else bit(core, row)
        donor_val = bit(case["archive_table"], scatter(row, permutation))
        require(value == donor_val, f"{unit}: archive transform at row {row}.")

    gates = case["witness_gates"]
    require(len(gates) == case["proved_value"] == case["archive_minimum"] + 1,
            f"{unit}: inconsistent gate count.")
    for row in range(128):
        core_row = gather(row, kept)
        operand = bit(row, frozen)
        partner = case["partner"]
        if partner == -1:
            other = bit(core, core_row)
            rebuilt = operand & other if and_gate else operand | other
        else:
            index = kept.index(partner)
            other = bit(core_row, index)
            merged = operand & other if and_gate else operand | other
            rebuilt = bit(core, (core_row & ~(1 << index)) | (merged << index))
        expected = bit(full, row)
        require(rebuilt == expected, f"{unit}: reconstruction at row {row}.")
        require(circuit_output(gates, case["output"], row) == expected,
                f"{unit}: witness at row {row}.")


def verify_source(case, path):
    source = path.read_bytes()
    require(hashlib.sha256(source).hexdigest() == case["source_sha256"],
            f"{case['unit']}: source hash mismatch.")
    code = source.decode("utf-8-sig")
    ref = case["archive_module"]
    table = case["archive_table"]
    count = case["archive_minimum"]
    table_term = rf"\({table}\s*:\s*(?:ℕ|Nat)\)\.testBit"
    start = code.rfind("theorem PEqualNP.Outside." + ref)
    require(start >= 0, f"{case['unit']}: missing archive theorem.")
    upper, _, lower = code[start:start + 1200].partition("∧")
    upper_ok = re.search(
        rf"HasCircuitSize 6\s+[^\n]*{table_term}[^\n]*\b{count}\s*$", upper)
    lower_ok = re.search(
        rf"HasCircuitSize 6\s+[^\n]*{table_term}[^\n]*\s+t\s*→\s*{count}\s*≤\s*t", lower)
    require(upper_ok and lower_ok, f"{case['unit']}: archive theorem signature mismatch.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cases", type=Path, default=Path(__file__).with_name("cases.json"))
    parser.add_argument("--source-dir", type=Path, help="Optionally check matching local Lean source texts.")
    args = parser.parse_args()
    cases = json.loads(args.cases.read_text(encoding="utf-8"))
    n = len({case["unit"] for case in cases})
    require(n == len(cases) and n > 0, "Each case must be a distinct unit.")
    for case in cases:
        verify(case)
        if args.source_dir:
            verify_source(case, args.source_dir / (case["archive_module"] + ".lean"))
    print(f"Verified {n} distinct circuit lifts by exhaustive truth-table evaluation.")
    if args.source_dir:
        print("Pinned archive proof texts matched their hashes and theorem signatures.")


if __name__ == "__main__":
    main()
