"""Independently replay wire witnesses against every Boolean input."""
import argparse
from collections import Counter
import csv
import json
from pathlib import Path
import re


def normal_form_gate_count(masks, inner_is_and):
    """Rebuild the reference left folds using symbolic nodes."""
    nodes = set()

    def fold(operation, children):
        result, *rest = children
        for child in rest:
            result = operation, frozenset((result, child))
            nodes.add(result)
        return result

    outer = []
    for mask in masks:
        leaves = [i for i in range(7) if mask >> i & 1]
        outer.append(fold(inner_is_and, leaves))
    fold(not inner_is_and, outer)
    return len(nodes)


def main():
    parser = argparse.ArgumentParser()
    home = Path(__file__).parent
    parser.add_argument("--sources", type=Path, default=home / "sources.csv")
    parser.add_argument("--witnesses", type=Path, default=home / "witnesses.json")
    parser.add_argument("--bounds", type=Path, default=home / "bounds.csv")
    args = parser.parse_args()

    expected = {}
    regex = r"Increasing seven-input function with table ([0-9]+): each fan-in-two AND/OR/NOT circuit for it has an AND/OR one no larger"
    with args.sources.open(encoding="ascii", newline="") as stream:
        for entry in csv.DictReader(stream):
            ident = entry["id"]
            match = re.fullmatch(regex, entry["title"])
            assert re.fullmatch(r"L-meta-[0-9]+", ident) and ident not in expected and match
            expected[ident] = match[1]
    assert len(expected) == 361

    contents = json.loads(args.witnesses.read_text(encoding="utf-8"))
    records = contents["witnesses"]
    assert contents["input_wires"] == 7
    assert len(records) == len(expected)
    assert {row["id"] for row in records} == expected.keys()
    with args.bounds.open(encoding="utf-8", newline="") as stream:
        csv_rows = list(csv.DictReader(stream))
    assert len(csv_rows) == len(expected)
    by_id = {row["id"]: row for row in csv_rows}
    assert by_id.keys() == expected.keys()
    improved = 0
    histogram = Counter()
    for record in records:
        ident = record["id"]
        table = expected[ident]
        assert record["table"] == table
        assert all(str(record[key]) == value for key, value in by_id[ident].items())
        table = int(table)
        assert 0 <= table < (1 << 128)
        ops = record["gates"]
        assert record["and_or_gates"] == len(ops)
        histogram[len(ops)] += 1
        improved += len(ops) < min(record["dnf_dag_gates"], record["cnf_dag_gates"])
        for i, (op, a, b) in enumerate(ops, 7):
            assert op in ("and", "or") and 0 <= a < i and 0 <= b < i, (ident, i)
        root = record["out"]
        assert 0 <= root < 7 + len(ops), ident
        used = {root}
        for i in range(6 + len(ops), 6, -1):
            assert i in used, (ident, "unreachable gate", i)
            used.update(ops[i - 7][1:])
        expected_mins = [r for r in range(128) if table >> r & 1 and not any(
            table >> s & 1 for s in range(r) if (s & r) == s
        )]
        expected_maxes = [r ^ 127 for r in range(128) if not table >> r & 1 and not any(
            not table >> s & 1 for s in range(r + 1, 128) if (s & r) == r
        )]
        assert record["minterms"] == expected_mins, ident
        assert record["maxclauses"] == expected_maxes, ident
        assert record["dnf_dag_gates"] == normal_form_gate_count(expected_mins, True), ident
        assert record["cnf_dag_gates"] == normal_form_gate_count(expected_maxes, False), ident
        assert all(any(((table >> r) ^ (table >> (r | 1 << bit))) & 1 for r in range(128))
                   for bit in range(7)), ident
        for r in range(128):
            values = [bool(r >> i & 1) for i in range(7)]
            for op, a, b in ops:
                values.append((values[a] and values[b]) if op == "and" else (values[a] or values[b]))
            assert values[root] == bool(table >> r & 1), (ident, r)
    print(f"Verified {len(records)} circuits over {128 * len(records):,} input rows")
    print("Gate histogram:", dict(sorted(histogram.items())))
    print(f"Strict improvements over both constructed normal-form DAGs: {improved}")


if __name__ == "__main__":
    main()
