"""Derived from lower-audit/verify-cofactor.py with forced-core overlap pruning."""
from functools import lru_cache
from itertools import combinations
from time import process_time
import argparse
import struct

T = 340277170583424297608986083653184389120
ROWS_ONE = (10, 15, 23, 27, 29, 30, 31, 32, 36, 39, 40, 41, 42,
            43, 44, 45, 47, 48, 49, 50, 51, 52, 54, 55, 56)

def run(fixed, rows, limit):
    start = process_time()
    pattern = tuple((T >> (2*r + fixed)) & 1 for r in rows)
    full = (1 << len(rows)) - 1
    target = sum(value << j for j, value in enumerate(pattern))
    one = tuple(j for j, value in enumerate(pattern) if value)
    zero = tuple(j for j, value in enumerate(pattern) if not value)
    false_rows = sum(1 << j for j in zero)
    assert len(one) and len(zero)
    pairs = sum(false_rows << (k * len(rows)) for k in range(len(one)))
    xw = sorted(sum(bool(r & (1 << i)) << j for j, r in enumerate(rows)) for i in range(6))
    assert len(xw) == len(set(xw))
    labels = dict(zip(rows, pattern))
    for i in range(6):
        assert any(labels[r] != labels.get(r ^ (1 << i), labels[r]) for r in rows), i

    @lru_cache(maxsize=8192)
    def cover(wire):
        directed = undirected = 0
        negative_high = false_rows & wire
        negative_low = false_rows ^ negative_high
        for i, bit in enumerate(one):
            shift = i * len(rows)
            if wire & (1 << bit):
                directed |= negative_low << shift
            else:
                undirected |= negative_high << shift
        return directed, undirected | directed

    def combine_covers(wires, mode):
        result = 0
        for wire in wires:
            result |= cover(wire)[mode]
        return result

    width = len(rows)
    mask = (1 << width) - 1
    tight_passed = 0
    tight_pruned = 0

    @lru_cache(maxsize=30000)
    def forced_core_ok(state):
        if process_time() - start > 190:
            raise RuntimeError("bounded to 50 CPU seconds")
        covers = [cover(w)[0] for w in state]
        suffix = [0] * (len(state) + 1)
        for j in range(len(state) - 1, -1, -1):
            suffix[j] = suffix[j + 1] | covers[j]
        whole_hulls = 0
        prefix = 0
        for j, covered in enumerate(covers):
            exclusive = covered & ~(prefix | suffix[j + 1])
            prefix |= covered
            if not exclusive:
                continue
            rows_touched = []
            columns_touched = 0
            while exclusive:
                first_bit = (exclusive & -exclusive).bit_length() - 1
                r = first_bit // width
                shift = r * width
                rows_touched.append(shift)
                columns_touched |= (exclusive >> shift) & mask
                exclusive &= ~(mask << shift)
            hull = sum(columns_touched << shift for shift in rows_touched)
            if hull & whole_hulls:
                return False
            whole_hulls |= hull
        return True

    def add_if_valid(smaller, base, w, mode):
        nonlocal tight_passed, tight_pruned
        state = tuple(sorted(base + (w,)))
        packed = struct.pack(f"<{len(state)}Q", *state)
        if packed in smaller:
            return
        if len(smaller) > 600000:
            raise RuntimeError("bounded 600000-state BFS level limit")
        if len(state) == left - 1 and not unate_ok(state):
            return
        if not mode:
            if not forced_core_ok(state):
                tight_pruned += 1
                return
            tight_passed += 1
        smaller.add(packed)

    @lru_cache(maxsize=30000)
    def unate_ok(state):
        # One unit of slack; any nonmonotonic continuation must be a formula
        # with one NOT, so it is unate over all remaining frontier wires.
        if combine_covers(state, 0) == pairs:
            return True
        signs = [cover(w) for w in state]
        both_suffix = [0] * (len(signs)+1)
        for j in range(len(signs)-1,-1,-1):
            both_suffix[j] = both_suffix[j+1] | signs[j][1]
        def extend(j, covered):
            if covered == pairs:
                return True
            if (covered | both_suffix[j]) != pairs:
                return False
            forward, both = signs[j]
            reverse = both ^ forward
            return extend(j+1,covered | forward) or extend(j+1,covered | reverse)
        return extend(0,0)

    counts = []
    current = {struct.pack(f"<{len(xw)}Q", *xw)}
    attempts = 1
    for left in range(limit, 0, -1):
        counts.append(len(current))
        tight = sum(len(ws)//8 == left + 1 for ws in current)
        print("tight", left, tight, "loose", len(current)-tight, flush=True)
        if process_time() - start > 190 or sum(counts) > 2100000:
            raise RuntimeError("bounded BF search limit")
        smaller = set()
        for seen_count, packed in enumerate(current):
            if seen_count % 4096 == 0 and process_time() - start > 190:
                raise RuntimeError('bounded CPU search limit')
            state = struct.unpack(f"<{len(packed)//8}Q", packed)
            size = len(state)
            available = set(state)
            marked = [((), state)]
            for i, a in enumerate(state):
                marked.append(((a,), state[:i] + state[i+1:]))
            marked.extend(((a,b), state[:i] + state[i+1:j] + state[j+1:])
                          for (i,a), (j,b) in combinations(enumerate(state), 2))
            for dropped, base in marked:
                n = len(base) + 1
                if n > left:
                    continue
                mode = int(n < left)
                cov = combine_covers(base, mode)
                need = pairs ^ cov
                if len(dropped) == 0:
                    possible = (w for a in state for w in (a ^ full,))
                    for a, b in combinations(state, 2):
                        for w in (a & b, a | b):
                            if w and w != full and w not in available:
                                attempts += 1
                                if n == 1 and w == target:
                                    raise AssertionError('target reached')
                                if need & ~cover(w)[mode] == 0:
                                    add_if_valid(smaller, base, w, mode)
                elif len(dropped) == 1:
                    a, = dropped
                    possible = (a ^ full,)
                    for b in base:
                        for w in (a & b, a | b):
                            if w and w != full and w not in available:
                                attempts += 1
                                if n == 1 and w == target:
                                    raise AssertionError('target reached')
                                if need & ~cover(w)[mode] == 0:
                                    add_if_valid(smaller, base, w, mode)
                else:
                    a, b = dropped
                    possible = (a & b, a | b)
                for w in possible:
                    if w and w != full and w not in available:
                        attempts += 1
                        if n == 1 and w == target:
                            raise AssertionError('target reached')
                        if need & ~cover(w)[mode] == 0:
                            add_if_valid(smaller, base, w, mode)
        print('left', left, 'retained', len(current), 'checked so far', attempts,
              'seconds', round(process_time() - start, 2), flush=True)
        current = smaller
    print("tight candidate calls", tight_passed, "passed", tight_pruned, "pruned", forced_core_ok.cache_info(), flush=True)
    assert not current
    print('all pruned', 'retained', sum(counts), 'attempted', attempts,
          'layers', list(reversed(counts + [len(current)])), flush=True)
    return sum(counts), attempts


if __name__ == "__main__":
    rows = tuple(range(64))
    retained, attempted = run(1, rows, 11)
    if (retained, attempted) != (332260, 38044818):
        raise SystemExit("Unexpected closure counts")
