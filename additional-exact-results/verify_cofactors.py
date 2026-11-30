import itertools
import json
from pathlib import Path
here = Path(__file__).resolve().parent
selected = ["L-meta-113496", "L-meta-113027"]

def pack(bits, on=()):
    return sum(1 << i for i in range(1 << bits)
               if all(i >> k & 1 for k in on))

def cofactor(table, j, value, n):
    compressed = 0
    mask = (1 << j) - 1
    for i in range(1 << (n - 1)):
        expanded = (i & mask) | ((i & ~mask) << 1) | (value << j)
        compressed |= ((table >> expanded) & 1) << i
    return compressed

def restrictions(root, coordinates):
    nodes = [root]
    layers = [nodes]
    remaining = list(range(7))
    for coordinate in coordinates:
        j = remaining.index(coordinate)
        n = len(remaining)
        assert all(cofactor(f, j, 0, n) != cofactor(f, j, 1, n) for f in nodes)
        nodes = [cofactor(f, j, b, n) for f in nodes for b in (0, 1)]
        U = pack(n - 1)
        assert all(f not in (0, U) for f in nodes)
        layers.append(nodes)
        remaining.remove(coordinate)
    return layers

def reachable4():
    U = pack(4)
    inputs = tuple(pack(4, (j,)) for j in range(4))
    states = {()}
    seen = set(inputs) | {0, U}
    for step in range(4):
        nxt = set()
        for old in states:
            wires = inputs + old
            fresh = {U ^ w for w in wires}
            for x, y in itertools.combinations(wires, 2):
                fresh.add(x & y)
                fresh.add(x | y)
            fresh.difference_update(wires)
            fresh.difference_update((0, U))
            seen.update(fresh)
            if step < 3:
                nxt.update(tuple(sorted((*old, wire))) for wire in fresh)
        states = nxt
    return seen

def main():
    reachable = reachable4()
    for ident in selected:
        record = json.loads((here / (ident + ".json")).read_text())
        assert record["id"] == ident
        root = int(record["root"])
        coordinates = record["restriction_coordinates"]
        assert len(coordinates) == 3 and len(set(coordinates)) == 3
        layers = restrictions(root, coordinates)
        assert layers == [list(map(int, values)) for values in record["restriction_layers"]]
        assert not reachable.intersection(layers[-1])

        gates = record["gates"]
        assert record["size"] == len(gates) == 11
        for row in range(128):
            wires = [(row >> bit) & 1 for bit in range(7)]
            for op, a, b in gates:
                assert op in ("and", "or")
                assert 0 <= a < len(wires) and 0 <= b < len(wires)
                wires.append(wires[a] & wires[b] if op == "and" else wires[a] | wires[b])
            assert wires[record["output_wire"]] == (root >> row) & 1
        print(f"{ident}: exact size 11, both bounds replayed")


if __name__ == "__main__":
    main()
