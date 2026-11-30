"""Replay the new circuits and any associated exact frontier certificates."""
import gzip
import json
from collections import Counter
from pathlib import Path

from verify_frontier import verify as verify_frontier

here = Path(__file__).resolve().parent
vertices = json.loads((here / 'witnesses.json').read_text())
assert len(vertices) == 126
assert len({row['id'] for row in vertices}) == len(vertices)
sizes = {}
for row in vertices:
    table = int(row['table'])
    assert 0 < table < (1 << 128) - 1
    nodes = [sum(1 << x for x in range(128) if (x >> i) & 1) for i in range(7)]
    for op, a, b in row['gates']:
        assert op in ('and','or') and 0 <= a < len(nodes) and 0 <= b < len(nodes)
        nodes.append(nodes[a] & nodes[b] if op == 'and' else nodes[a] | nodes[b])
    assert 0 <= row['out'] < len(nodes) and nodes[row['out']] == table
    assert all(any(((table >> x) ^ (table >> (x ^ (1 << i)))) & 1
                   for x in range(128)) for i in range(7))
    sizes[row['id']] = (len(row['gates']), row['table'])

print(f'Verified {len(vertices)} circuits against {len(vertices) * 128:,} input rows')
print(dict(sorted(Counter(size for size, _ in sizes.values()).items())))
for path in sorted((here / 'frontiers').glob('*.json.gz')):
    with gzip.open(path, 'rt', encoding='ascii') as stream:
        rec = json.load(stream)
    size, table = sizes[rec['id']]
    assert rec['table'] == table and rec['upper'] == size and rec['excluded'] == size - 1
    assert len(rec['states']) == size
    rows = rec['rows']
    assert len(rows) == len(set(rows)) and all(0 <= r < 128 for r in rows)
    f = int(table)
    assert all(any(r ^ (1 << i) in rows and ((f >> r) ^ (f >> (r ^ (1 << i)))) & 1
                   for r in rows) for i in range(7))
    assert verify_frontier(rec) == list(map(tuple, rec['pairs']))
    print(f"Verified {rec['id']} exact size {size}, {len(rows)} rows, {sum(map(len, rec['states']))} states")
