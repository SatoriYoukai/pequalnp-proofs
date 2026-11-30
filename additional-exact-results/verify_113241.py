from itertools import permutations

TARGET = 340282366920627684543579196554337058816
RESTRICTION = 18446724973922877440
CANONICAL = 16927035286538995848
PIN = (4, 5, 3, 2, 1, 0)
GATES = (
    ("or", 0, 1), ("and", 2, 4), ("or", 4, 3), ("and", 7, 9),
    ("and", 5, 4), ("or", 2, 3), ("or", 8, 10), ("and", 11, 12),
    ("or", 13, 5), ("or", 14, 6), ("and", 15, 16),
)


def eval_circuit(row):
    wires = [(row >> i) & 1 for i in range(7)]
    for op, a, b in GATES:
        wires.append(wires[a] & wires[b] if op == "and" else wires[a] | wires[b])
    return wires[-1]


def reroute(row, pin):
    return sum(((row >> i) & 1) << pos for i, pos in enumerate(pin))


assert all((TARGET >> row) & 1 == eval_circuit(row) for row in range(128))
assert all((TARGET >> row) & 1 == (RESTRICTION >> ((row >> 1) | (row & 1))) & 1
           for row in range(128))
assert all((RESTRICTION >> row) & 1 == (CANONICAL >> reroute(row, PIN)) & 1
           for row in range(64))
assert CANONICAL == min(sum(((RESTRICTION >> row) & 1) << reroute(row, p)
                           for row in range(64)) for p in permutations(range(6)))
assert (TARGET >> 72) & 1 != (TARGET >> 73) & 1
assert TARGET & 1 == 0 and (TARGET >> 126) & 1 == 1
print("L-meta-113241: witness, OR compression, essential input, and canonical permutation verified")
