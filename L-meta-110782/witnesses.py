"""Project-model witness evaluation for L-meta-110782."""
table = 340277170583424297608986083653184389120
cofactors = tuple(sum(((table >> (2*r + b)) & 1) << r for r in range(64))
                  for b in (0, 1))
assert cofactors == (18373274708889042944, 18445332302926970880)
assert cofactors[0] ^ cofactors[1] == 1 << 56

zero = [('A',0,4), ('A',6,2), ('O',7,5), ('O',6,2), ('A',1,3),
        ('A',10,8), ('A',9,5), ('O',11,12), ('O',3,4), ('A',13,14)]
one = [('O',1,2), ('A',3,6), ('O',0,2), ('A',4,8), ('O',7,9),
       ('A',3,4), ('O',10,11), ('A',5,12), ('A',0,1), ('A',2,14),
       ('A',11,15), ('O',13,16)]
original = [('O',2,3), ('A',4,7), ('O',1,3), ('A',5,9), ('O',8,10),
            ('A',4,5), ('A',0,12), ('O',11,13), ('A',6,14), ('A',1,2),
            ('A',3,16), ('A',12,17), ('O',15,18)]

def evaluate(n, gates, row):
    wires = [bool(row & (1 << i)) for i in range(n)]
    for op, left, right in gates:
        assert 0 <= left < len(wires) and 0 <= right < len(wires)
        assert op in {'A', 'O'}
        operands = wires[left], wires[right]
        wires.append(all(operands) if op == 'A' else any(operands))
    return wires[-1]

for name, n, gates, target, count in (
    ('x0=0', 6, zero, cofactors[0], 10),
    ('x0=1', 6, one, cofactors[1], 12),
    ('original', 7, original, table, 13),
):
    assert len(gates) == count
    sensitive = [
        next((r, r | (1 << i)) for r in range(1 << n) if not (r & (1 << i))
             and ((target >> r) ^ (target >> (r | (1 << i)))) & 1)
        for i in range(n)
    ]
    assert all(evaluate(n, gates, r) == bool(target & (1 << r))
               for r in range(1 << n))
    print(name, count, 'gates verified on', 1 << n, 'rows. Essential pairs:', sensitive)
