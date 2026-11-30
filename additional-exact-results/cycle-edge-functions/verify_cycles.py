#!/usr/bin/env python3
"""Regenerate the formulas, verify the circuits, and replay the lower bounds."""

import argparse
import gzip
import hashlib
from itertools import chain, combinations
from pathlib import Path


UPPER_NETLISTS = {
    5: (
        ("or", 1, 4),
        ("and", 0, 5),
        ("or", 1, 3),
        ("and", 2, 7),
        ("and", 3, 4),
        ("or", 6, 8),
        ("or", 9, 10),
    ),
    6: (
        ("or", 1, 5),
        ("and", 0, 6),
        ("or", 1, 3),
        ("and", 2, 8),
        ("or", 3, 5),
        ("and", 4, 10),
        ("or", 7, 9),
        ("or", 11, 12),
    ),
}


def cycle_edges(n):
    return {frozenset((vertex, (vertex + 1) % n)) for vertex in range(n)}


def contains_edge(edges, mask):
    return any(mask >> a & 1 and mask >> b & 1 for a, b in edges)


def evaluate_upper(n, gates):
    edges = cycle_edges(n)
    for mask in range(1 << n):
        wires = [bool(mask >> vertex & 1) for vertex in range(n)]
        for op, a, b in gates:
            if not 0 <= a < b < len(wires) or op not in ("and", "or"):
                raise ValueError("Malformed gate")
            if op == "and":
                output = wires[a] and wires[b]
                if mask.bit_count() == 1 and output:
                    raise ValueError("An AND gate accepted a singleton")
            else:
                output = wires[a] or wires[b]
            wires.append(output)
        if wires[-1] != contains_edge(edges, mask):
            raise ValueError(f"Wrong C{n} output at input {mask}")


def encode(n, size):
    edges = cycle_edges(n)
    independent = [
        frozenset(vertex for vertex in range(n) if mask >> vertex & 1)
        for mask in range(1 << n)
        if not contains_edge(edges, mask)
    ]
    maximal_independent = [
        row for row in independent if not any(row < other for other in independent)
    ]
    rows = sorted(edges, key=sorted) + maximal_independent
    clauses, variable_count = [], 0

    def new_variable():
        nonlocal variable_count
        variable_count += 1
        return variable_count

    values = []
    for row in rows:
        values.append([new_variable() for _ in range(n + size)])
        for index, value in enumerate(values[-1][:n]):
            clauses.append([value if index in row else -value])

    for gate in range(n, n + size):
        selectors = []
        for a, b in combinations(range(gate), 2):
            if gate == n:
                orbit = (
                    tuple(sorted(((a + shift) % n, (b + shift) % n)))
                    for shift in range(n)
                )
                if (a, b) != min(orbit):
                    continue
            for is_and in (False, True):
                select = new_variable()
                selectors.append(select)
                for row in values:
                    left, right, output = row[a], row[b], row[gate]
                    if is_and:
                        implications = [[-left, -right, output], [left, -output], [right, -output]]
                    else:
                        implications = [[left, right, -output], [-left, output], [-right, output]]
                    clauses.extend([[-select, *clause] for clause in implications])
        clauses.append(selectors)

    for index, row in enumerate(values):
        clauses.append([row[-1] if index < len(edges) else -row[-1]])
    return variable_count, clauses


def dimacs(variable_count, clauses):
    lines = [f"p cnf {variable_count} {len(clauses)}"]
    lines.extend(" ".join(map(str, clause)) + " 0" for clause in clauses)
    return ("\n".join(lines) + "\n").encode("ascii")


def replay_rup(original_clauses, data):
    clauses = dict(enumerate(original_clauses, 1))
    last_addition = len(clauses)

    def read_integer(byte):
        value = byte & 127
        shift = 0
        while byte & 128:
            shift += 7
            byte = next(data)
            value |= (byte & 127) << shift
        return -(value >> 1) if value & 1 else value >> 1

    def read_list():
        result = []
        while byte := next(data):
            result.append(read_integer(byte))
        return result

    for action in data:
        if action == ord("d"):
            for identifier in read_list():
                del clauses[identifier]
            continue
        if action != ord("a"):
            raise ValueError(f"Unknown LRAT action {action}")
        identifier = read_integer(next(data))
        if identifier <= last_addition:
            raise ValueError(f"Out-of-order LRAT addition {identifier}")
        last_addition = identifier
        clause = read_list()
        hints = read_list()
        assignment = {-literal for literal in clause}
        conflict = any(-literal in assignment for literal in assignment)
        for hint in hints:
            if conflict:
                break
            if hint < 0:
                raise ValueError("This checker requires RUP, not RAT")
            pending = set()
            for literal in clauses[hint]:
                if literal in assignment:
                    raise ValueError("Satisfied clause used as a RUP hint")
                if -literal not in assignment:
                    pending.add(literal)
            if len(pending) > 1:
                raise ValueError("Nonunit clause used as a RUP hint")
            if pending:
                assignment.update(pending)
            else:
                conflict = True
        if not conflict:
            raise ValueError(f"RUP failed for clause {identifier}")
        if not clause:
            return
        clauses[identifier] = clause
    raise ValueError("Certificate does not derive the empty clause")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit-cnf", metavar="DIRECTORY", type=Path)
    args = parser.parse_args()

    for n, gates in UPPER_NETLISTS.items():
        evaluate_upper(n, gates)
        variable_count, clauses = encode(n, len(gates) - 1)
        formula = dimacs(variable_count, clauses)
        print(f"C{n} DIMACS SHA-256 {hashlib.sha256(formula).hexdigest()}", flush=True)
        if args.emit_cnf is not None:
            args.emit_cnf.mkdir(parents=True, exist_ok=True)
            (args.emit_cnf / f"cycle{n}.cnf").write_bytes(formula)
        proof_path = Path(__file__).with_name(f"cycle{n}.lrat.gz")
        with gzip.open(proof_path, "rb") as proof:
            chunks = iter(lambda: proof.read(64 * 1024), b"")
            replay_rup(clauses, chain.from_iterable(chunks))
        print(f"C{n} exact size {len(gates)} verified ({1 << n} upper rows and lower LRAT)", flush=True)


if __name__ == "__main__":
    main()
