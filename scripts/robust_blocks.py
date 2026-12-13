#!/usr/bin/env python3
"""Small cofactor tests from Yianni–Allahyar, Definitions 5.6–5.7.

Python 3.10+, standard library. Truth-table bit t is the value on row t.
The two exclusion checks split the six-cube into halves and quarters.
"""
from itertools import combinations
from math import comb

# First character is row 0. Discovered by local search, verified directly below.
WITNESS = (
    '1111011101000010000110100001001110010110110111011100000100100101'
    '0100110011101000111110100111100100011110111000110111000010101100'
)


def faces(n, k):
    """Rows of each k-dimensional coordinate face, in induced binary order."""
    for free in combinations(range(n), k):
        mask = sum(1 << j for j in free)
        for fixed in range(1 << n):
            if not fixed & mask:
                yield [row for row in range(1 << n) if row & ~mask == fixed]


def restrict(table, rows):
    return sum(((table >> t) & 1) << j for j, t in enumerate(rows))


def pairs(n):
    """Four lists of rows per pair, aligned on the other n-2 variables."""
    for i, j in combinations(range(n), 2):
        a, b = 1 << i, 1 << j
        base = [t for t in range(1 << n) if not t & (a | b)]
        yield [[t | v for t in base] for v in (0, a, b, a | b)]


def separated(table, tests):
    return all(len({restrict(table, rows) for rows in group}) == 4 for group in tests)


def small(n):
    tests = list(pairs(n))
    return [t for t in range(1 << (1 << n)) if separated(t, tests)]


def extensions(tables, n, valid):
    """Join two good n-bit tables, enforcing every crossing four-face.

    Each bit of an integer denotes a possible high half. On each common
    three-face we intersect this candidate set with compatible high halves.
    """
    compatible = [[h for h in range(256) if (lo | (h << 8)) in valid]
                  for lo in range(256)]
    filters = []
    for rows in faces(n, 3):
        labels = bytes(restrict(t, rows) for t in tables)
        by_label = [0] * 256
        for j, label in enumerate(labels):
            by_label[label] |= 1 << j
        # The classes are disjoint, so ordinary sum also gives their union.
        allowed = [sum(by_label[h] for h in hs) for hs in compatible]
        filters.append((labels, allowed))
    initial = (1 << len(tables)) - 1
    for j, lo in enumerate(tables):
        bits = initial
        for labels, allowed in filters:
            bits &= allowed[labels[j]]
            if not bits:
                break
        while bits:
            idx = (bits & -bits).bit_length() - 1
            yield lo | (tables[idx] << (1 << n))
            bits &= bits - 1


def check_squares(five, valid):
    """Alternative six-bit test using the directed graph of valid five-faces."""
    adj = {x: set() for x in valid}
    for t in five:
        adj[t & 65535].add(t >> 16)
    # The last two coordinates index the four quarters x,y,z,w.
    # For each quarter store the 24 two-dimensional faces of its 4-cube.
    rows = list(faces(4, 2))
    cuts = {x: [restrict(x, r) for r in rows] for x in valid}
    walks = distinct = survivors = 0
    for x in valid:
        for y in adj[x]:
            for z in adj[x]:
                for w in adj[y] & adj[z]:
                    walks += 1
                    # Equal quarters would already give equal cofactors
                    # of the last pair on every crossing two-face.
                    if len({x, y, z, w}) != 4:
                        continue
                    distinct += 1
                    if all((a | b << 4 | c << 8 | d << 12) in valid
                           for a, b, c, d in zip(cuts[x], cuts[y], cuts[z], cuts[w])):
                        survivors += 1
    print('ordered squares, distinct corners, survivors:', walks, distinct, survivors)
    assert (walks, distinct, survivors) == (3081792, 364896, 0)


def main():
    if not __debug__:
        raise SystemExit('Run without -O so that the assertions are checked.')
    assert not small(3)
    print('S4 on three inputs: 0 tables')
    four = small(4)
    valid = set(four)
    five = list(extensions(four, 4, valid))
    six = list(extensions(five, 5, valid))
    for n, tables, expected in [(4, four, (9816, 4224)), (5, five, (109728, 53760)),
                                (6, six, (0, 0))]:
        counts = len(tables), sum(t.bit_count() % 2 for t in tables)
        print(f'4-robust on {n} inputs: total, odd = {counts}')
        assert counts == expected
    check_squares(five, valid)

    t = int(WITNESS[::-1], 2)
    assert len(WITNESS) == 128 and t.bit_count() == 65
    tests = list(pairs(5))
    checks = [separated(restrict(t, r), tests) for r in faces(7, 5)]
    assert len(checks) == comb(7, 5) * 4 and all(checks)
    print('7 inputs: weight', t.bit_count(), 'all', len(checks), 'five-faces pass')


if __name__ == '__main__':
    main()
