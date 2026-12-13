#!/usr/bin/env python3
"""Finite checks for docs/decoder-roadmap.md. Python 3.10+, no solver or file I/O."""

from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, product

ROWS = range(8)
FULL = 255
INPUTS = frozenset(sum(((t >> j) & 1) << t for t in ROWS) for j in range(3))
MAJ = sum((t.bit_count() >= 2) << t for t in ROWS)
PAR = sum((t.bit_count() % 2) << t for t in ROWS)


def table(f):
    """Repository order, least significant row first."""
    return ''.join(str((f >> i) & 1) for i in ROWS)


@cache
def binary_outputs(a, b):
    # Select any subset of four disjoint cells (the 16 binary operations).
    cells = (FULL ^ (a | b), b & ~a, a & ~b, a & b)
    return {sum(c for j, c in enumerate(cells) if op >> j & 1) for op in range(16)}


def reachable():
    """Include all old wires. Recomputing a wire never helps with free reuse."""
    states = [{INPUTS}]
    layers = []
    for s in range(4):
        layers.append(set().union(*states[s]))
        if s == 3:
            break
        states.append({state | {g} for state in states[s]
                       for a, b in combinations_with_replacement(sorted(state), 2)
                       for g in binary_outputs(a, b) if g not in state})
    # At most three new columns can never exhaust the 256-column universe.
    # A fresh column always exists here (the projections generate all tables).
    assert all(x <= y for x, y in zip(layers, layers[1:]))
    return layers, states


@cache
def tree_errors(f, depth, mask=FULL):
    """Constant leaves. The two children may use different queries."""
    if not depth:
        return min((mask & f).bit_count(), (mask & ~f).bit_count())
    return min(tree_errors(f, depth - 1, mask & a) +
               tree_errors(f, depth - 1, mask & ~a) for a in INPUTS)


def minimal_errors(f, reachable_tables):
    # Each mask names the rows where one circuit is wrong.
    out = set()
    for e in sorted((f ^ g for g in reachable_tables), key=int.bit_count):
        if not any((a & e) == a for a in out):
            out.add(e)
    return out


def check_profiles(layers):
    assert [len(layer) for layer in layers] == [3, 38, 152, 232]
    print('distinct tables through budgets 0..3:', [len(layer) for layer in layers])
    for f, queries, gates in [(PAR, [4, 4, 4, 0], [4, 4, 0, 0]),
                              (MAJ, [4, 2, 2, 0], [2, 2, 1, 1])]:
        q = [tree_errors(f, d) for d in range(4)]
        e = [min((g ^ f).bit_count() for g in layer) for layer in layers]
        assert (q, e) == (queries, gates)
        print(table(f), 'query errors:', q, 'gate errors:', e)
    a, b, c = sorted(INPUTS)
    assert ((a & b) | (c & (a | b))) == MAJ
    assert (a ^ b ^ c) == PAR
    for s in (2, 3):
        er = minimal_errors(MAJ, layers[s])
        assert er == {1 << i for i in range(1, 7)} | {129}
        hitting = [m for m in range(256) if all(m & d for d in er)]
        assert set(hitting) == {127, 254, 255}
        print('MAJ budget', s, 'minimal errors:', sorted(er), 'all hitting sets:', hitting)
    for s, expected in enumerate([(89, 0), (48, 0), (24, 24)]):
        ties, identical = [], []
        for f in range(256):
            x, y = (minimal_errors(f, layer) for layer in layers[s:s+2])
            err = min(map(int.bit_count, x))
            if err and err == min(map(int.bit_count, y)):
                ties.append(f)
                if x == y:
                    identical.append(f)
        assert (len(ties), len(identical)) == expected
        print(f'{s} -> {s+1}: positive uniform ties {len(ties)}, '
              f'all-weight ties {len(identical)}')
        if set(ties) - set(identical):
            f = min(set(ties) - set(identical))
            x, y = (minimal_errors(f, layer) for layer in layers[s:s+2])
            e = min(e for e in y if not any(a & e == a for a in x))
            print('  uniform-only example:', table(f), 'test rows:', table(FULL ^ e))
    shapes = Counter(tuple(sorted(e.bit_count() for e in minimal_errors(f, layers[3])))
                     for f in identical)
    assert shapes == {(1,) * 7: 16, (1,) * 6 + (2,): 8}
    print('minimal error set sizes, budget 3 on the 24 ties:', dict(shapes))


def signed(wires):
    return wires | {0, FULL} | {FULL ^ w for w in wires}


def check_progress(layers):
    """A step preserving all single-wire scores, even with signed observers."""
    a, b, c = sorted(INPUTS)
    d, e = a | c, ~a & c
    u, v, z = b ^ d, b ^ e, a ^ b
    old = INPUTS | {d, e, u, v}
    new = old | {z}
    assert PAR ^ z == c and PAR ^ u == a & c
    assert PAR ^ (FULL ^ z) == FULL ^ c and PAR ^ v == a & ~c
    assert minimal_errors(PAR, old) == minimal_errors(PAR, new)
    assert minimal_errors(PAR, signed(old)) == minimal_errors(PAR, signed(new))
    assert PAR not in signed(new) and PAR == z ^ c
    assert all(PAR not in binary_outputs(x, y)
               for x, y in combinations_with_replacement(sorted(old), 2))
    print('unchanged single-wire scores, also with signs: parity cost 2 -> 1')

    u0 = b ^ c
    f = u0 & ~z
    assert table(f) == '00011000' and f in layers[3] - layers[2]
    assert minimal_errors(f, INPUTS | {u0}) == minimal_errors(f, INPUTS | {u0, z})
    assert minimal_errors(f, signed(INPUTS | {u0})) != minimal_errors(f, signed(INPUTS | {u0, z}))


def outputs(wires):
    return set().union(*(binary_outputs(x, y)
                         for x, y in combinations_with_replacement(sorted(wires), 2)))


def check_shortest(layers, states):
    """Propagate possible targets of shortest computations backward along edges."""
    pending = {}
    ordinary, with_signs = set(), set()
    for s in (3, 2, 1):
        harder = (layers[s+1] if s < 3 else set(range(256))) - layers[s]
        previous = {}
        seen = set()
        for new in states[s]:
            last = outputs(new) & harder
            seen.update(last)
            targets = last | pending.get(new, set())
            if not targets:
                continue
            for z in new - INPUTS:
                old = new - {z}
                if old not in states[s-1] or z not in outputs(old):
                    continue
                previous.setdefault(old, set()).update(targets)
                for f in targets:
                    if minimal_errors(f, old) == minimal_errors(f, new):
                        ordinary.add(f)
                    if minimal_errors(f, signed(old)) == minimal_errors(f, signed(new)):
                        with_signs.add(f)
        assert seen == harder
        pending = previous
    assert len(ordinary) == 156 and not with_signs
    full = layers + [set(range(256))]
    by_size = [len(ordinary & (full[s] - full[s-1])) for s in (2, 3, 4)]
    assert by_size == [52, 80, 24]
    print('targets with an invisible nonfinal step on a shortest path, '
          'ordinary / signed:', len(ordinary), len(with_signs))
    print('ordinary counts at exact sizes 2, 3, 4:', by_size)


def check_joint(states):
    a, b, c = sorted(INPUTS)
    u, v = a ^ b, a ^ c
    targets = [{PAR}, {PAR, u}, {PAR, v}, {PAR, u, v}]
    costs = [next(s for s, level in enumerate(states) if any(t <= a for a in level))
             for t in targets]
    assert costs == [2, 2, 2, 3]
    print('joint costs for {p}, {p,u}, {p,v}, {p,u,v}:', costs)


def check_dense_four():
    """One bit per signed triple. Test residual functions, not circuit bounds."""
    assignments = range(16)
    # Each slot forbids one specific pattern on its triple.
    bad = [sum(1 << t for t in assignments if t & triple == pattern)
           for triple in assignments if triple.bit_count() == 3
           for pattern in assignments if pattern & triple == pattern]
    assert len(set(bad)) == len(bad) == 32
    slots = set(range(32))
    separation = Counter()
    satisfied = [{i for i in slots if not (bad[i] >> t & 1)} for t in assignments]
    for k in (0, 1, 2):
        for deleted in combinations(slots, k):
            live = slots.difference(deleted)
            for i, j in combinations(live, 2):
                # For each orientation fix every other slot to agree with
                # the chosen assignment. Evaluate SAT for the four settings.
                outputs = [0] * 4
                for x, y in ((i, j), (j, i)):
                    chosen = next(t for t in assignments if bad[x] >> t & 1
                                  and not (bad[y] >> t & 1))
                    possible = (1 << 16) - 1
                    for h in (live & satisfied[chosen]) - {y}:
                        possible &= ~bad[h]
                    assert possible & ~bad[y] == 1 << chosen
                    for r, forbidden in enumerate((0, bad[i], bad[j], bad[i] | bad[j])):
                        outputs[r] = 2 * outputs[r] + bool(possible & ~forbidden)
                assert len(set(outputs)) >= 3
                separation[len(set(outputs))] += 1
    assert separation == {4: 230848, 3: 288}
    print('dense SAT, 4 variables: cofactor counts on two witness contexts:', dict(separation))


def check_slice(r):
    """Dense clause mask with r selector bits and two dummy variables."""
    # Signed, 1-based literals. Positive d and e are the dummy literals.
    d, e = r + 1, r + 2
    xs = range(1, r + 1)
    fixed = [(-z, i, j) for z in (d, e) for i, j in product((1, -1), (2, -2))]
    fixed += [(-i, -j, d) for i in xs for j in xs if i < j]
    optional = [(i, d, e) for i in xs]
    clauses = fixed + optional
    assert all(len(set(map(abs, cl))) == 3 for cl in clauses)
    assert len({frozenset(cl) for cl in clauses}) == len(clauses)
    for mask in range(1 << r):
        active = fixed + [cl for j, cl in enumerate(optional) if mask >> j & 1]
        sat = any(all(any(bits[abs(lit)-1] == (lit > 0) for lit in cl) for cl in active)
                  for bits in product((0, 1), repeat=r+2))
        assert sat == (mask.bit_count() <= 1)
    print(f'dense SAT, {r+2} variables: {1 << r} masks agree with weight <= 1')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O so that the assertions are checked.')
    layers, states = reachable()
    check_profiles(layers)
    check_progress(layers)
    check_shortest(layers, states)
    check_joint(states)
    check_dense_four()
    for r in range(3, 7):
        check_slice(r)
