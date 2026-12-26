"""Exact integer checks for the leak-removal range (standard library only).

Every number the manuscript prints about the witness family, the known
three-compartment models and the one-input example comes from here.
Vertex 0 is U, vertex 1 is O, the pairs (W_i, V_i) follow as (2i, 2i + 1),
and the subdivision chain P_1, ..., P_q occupies the last q indices.  An edge
(j, i) means j -> i; the leak is stored as the pseudo-edge (U, -1).
"""

# Standard Library
from fractions import Fraction
from functools import reduce
from math import gcd
from random import Random

# First Party
from ouropen_emit import Emitter

WITNESS_OUTPUT = 1


def graph(m, version, q, omitted, skipped):
    """Build M(m, version, q) minus omitted optional and skipped cross edges."""
    n = 2 * m + 2 + q
    pairs = list(range(2, 2 * m + 2, 2))
    chain = [1, *range(2 * m + 2, n), 2]
    edges = [(0, 1), *zip(chain, chain[1:])]
    if version == 'B':
        edges.append((1, 0))
    optional, cross = [], []
    for w in pairs:
        if w != 2:
            edges.extend([(1, w), (2, w + 1)])
            cross.extend((w, j) for v in pairs if v != w for j in (v, v + 1))
        edges.extend([(w, 0), (w, w + 1), (w + 1, 0)])
        if w != 2 or version == 'A':
            optional.append((w + 1, 1))
    edges.extend(e for i, e in enumerate(optional) if i not in omitted)
    edges.extend(e for i, e in enumerate(cross) if i not in skipped)
    if len(set(edges)) != len(edges):
        raise ValueError(f'repeated edge in {(m, version, q)}')
    return n, [0, *pairs[1:]], edges, len(optional), len(cross)


def strongly_connected(n, edges):
    """Forward and backward reachability from U both cover every vertex."""
    for reverse in (False, True):
        reached = {0}
        for _ in range(n):
            for a, b in edges:
                a, b = (b, a) if reverse else (a, b)
                if a in reached:
                    reached.add(b)
        if reached != set(range(n)):
            return False
    return True


def slot_starts(n, inputs, edges, port):
    """First k >= 1 at which the z^(n-1-k) slot of each N_i is nonzero.

    N_i has degree n - 1 - dist(i, port), and its k = 0 slot is constant.
    """
    dist = {port: 0}
    for step in range(1, n):
        dist.update({a: step for a, b in edges
                     if a not in dist and dist.get(b) == step - 1})
    return {i: max(1, dist[i]) for i in inputs}


def slot_count(n, inputs, edges, port):
    """Nonconstant slots predicted from the distances to the output."""
    starts = slot_starts(n, inputs, edges, port)
    return n + sum(n - start for start in starts.values())


def rank(rows):
    """Exact rational rank by primitive integer elimination."""
    pivots = {}
    for row in rows:
        while any(row):
            j = next(i for i, x in enumerate(row) if x)
            if j not in pivots:
                pivots[j] = row
                break
            other = pivots[j]
            a, b = row[j], other[j]
            row = [b * x - a * y for x, y in zip(row, other)]
            factor = reduce(gcd, row)
            if factor > 1:
                row = [x // factor for x in row]
    return len(pivots)


def coefficients(n, starts, port, edges, rates):
    """Nonconstant slots of D and N_i by the Faddeev-LeVerrier recurrence."""
    a = [[0] * n for _ in range(n)]
    for (src, dst), rate in zip(edges, rates):
        a[src][src] -= rate
        if dst >= 0:
            a[dst][src] += rate
    rows = [[(j, x) for j, x in enumerate(row) if x] for row in a]
    adj = [[int(i == j) for j in range(n)] for i in range(n)]
    out = []
    for k in range(1, n + 1):
        prod = [[sum(x * adj[j][col] for j, x in row) for col in range(n)]
                for row in rows]
        value, rem = divmod(-sum(prod[i][i] for i in range(n)), k)
        if rem:
            raise ArithmeticError('nonintegral characteristic coefficient')
        out.append(value)
        for i in range(n):
            prod[i][i] += value
        adj = prod
        if k < n:
            out.extend(adj[port][i] for i, start in starts.items()
                       if k >= start)
    if any(map(any, adj)):
        raise ArithmeticError('Cayley-Hamilton failed')
    return out


def jacobian(n, starts, port, edges, rates):
    """Exact Jacobian: every rate enters the map multilinearly."""
    base = coefficients(n, starts, port, edges, rates)
    cols = []
    for j in range(len(edges)):
        bumped = rates.copy()
        bumped[j] += 1
        moved = coefficients(n, starts, port, edges, bumped)
        cols.append([x - y for x, y in zip(moved, base)])
    return [list(row) for row in zip(*cols)]


def pattern(n, inputs, port, edges, leak, s, d):
    """Compare the slot count and ranks at one integer point with (s, d)."""
    if not strongly_connected(n, edges):
        raise ValueError(f'not strongly connected: {edges}')
    starts = slot_starts(n, inputs, edges, port)
    edges = [*edges, (leak, -1)]
    p = len(edges)
    rates = Random(20261220 + p).sample(range(2, 1000), p)
    rates[-1] = 1
    parent = jacobian(n, starts, port, edges, rates)
    rates[-1] = 0
    base = jacobian(n, starts, port, edges, rates)
    # J(h) = J0 + h J1. rank J0 = p - d puts h^d in every
    # p-minor. Rank 2p - d of [[J0, 0], [J1, J0]] then gives
    # some p-minor of h-order exactly d at this point.
    block = [row + [0] * p for row in base]
    for row, old in zip(parent, base):
        block.append([x - y for x, y in zip(row, old)] + old)
    got = (len(parent), rank(parent), rank([r[:-1] for r in base]),
           rank(block))
    want = (p + s, p, p - 1 - d, 2 * p - d)
    return dict(m=len(inputs), n=n, p=p, s=s, d=d, slots=got[0],
                ok=got == want, lrank=got[2])


def check(m, version, q, omitted, skipped):
    """Rank pattern of one witness at one pseudo-random integer point."""
    n, inputs, edges, n_opt, n_cross = graph(m, version, q, omitted, skipped)
    d = m - int(version == 'B') - len(omitted)
    s = m * q + len(omitted) + len(skipped)
    row = pattern(n, inputs, WITNESS_OUTPUT, edges, 0, s, d)
    return dict(row, n_opt=n_opt, n_cross=n_cross)


# The five models of Gogishvili, Section 5: (graph, inputs, output, leak),
# with compartments 0, 1, 2 as printed there.
GAMMA = [(0, 1), (1, 0), (1, 2), (2, 0), (2, 1)]
COMPLETE = [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]
KNOWN = [
    ('\\Gamma', GAMMA, [0, 1], 1, 0),
    ('\\Gamma', GAMMA, [0, 1], 2, 0),
    ('\\Gamma', GAMMA, [0, 2], 2, 0),
    ('K_3', COMPLETE, [0, 1], 0, 1),
    ('K_3', COMPLETE, [0, 1], 2, 0),
]


def known_models(out):
    """Excess and defect of the published three-compartment examples."""
    rows, square = [], 0
    for index, (name, edges, inputs, port, leak) in enumerate(KNOWN):
        m = len(inputs)
        s = slot_count(3, inputs, edges, port) - len(edges) - 1
        r = pattern(3, inputs, port, edges, leak, s, 1)
        out.check(f'known_{index}', r['ok'])
        out.check(f'known_bounds_{index}',
                  max(0, m - 1 - s) <= 1 <= m - int(port in inputs))
        square += s == 0
        ports = ','.join(map(str, inputs))
        rows.append(f'${name}$ & ${ports}$ & {port} & {leak} '
                    f'& {r["p"]} & {s} & {r["d"]} \\\\')
    out.emit('known_count', len(KNOWN), note='Published counterexamples')
    out.emit('known_square', square, note='Of these, models with s = 0')
    out.emit_table('known_rows', '\n'.join(rows))


def one_input_example(out):
    """Two rate vectors of W_A (m = 1) that only the leak tells apart."""
    n, inputs, edges, _, _ = graph(1, 'A', 0, set(), set())
    starts = slot_starts(n, inputs, edges, WITNESS_OUTPUT)
    order = [(0, 1), (2, 0), (2, 3), (3, 0), (3, 1), (1, 2)]
    out.check('example_edges', set(order) == set(edges))
    first = [Fraction(x) for x in (2, 1, 2, 1, 1, 1)]
    a, b, r, u, e, f = first
    big_b, big_c, big_m = b + r, u + e, b + r * e / a
    r2 = Fraction(4, 3)
    b2, e2 = big_b - r2, a * (big_m - big_b + r2) / r2
    second = [a, b2, r2, big_c - e2, e2, f]
    out.check('example_positive', min(second) > 0)

    def polynomials(rates, h):
        # Rates scaled by 6 are integers; slot k is homogeneous of degree k.
        scaled = [int(6 * x) for x in (*rates, h)]
        flat = iter(coefficients(n, starts, WITNESS_OUTPUT,
                                 [*order, (0, -1)], scaled))
        den, num = [], []
        for k in range(1, n + 1):
            den.append(Fraction(next(flat), 6**k))
            num.extend(Fraction(next(flat), 6**k)
                       for start in starts.values() if start <= k < n)
        return den, num

    den, num = polynomials(first, 0)
    out.check('example_leakless', (den, num) == polynomials(second, 0))
    out.check('example_zero_root', den[-1] == 0)
    leaky, leaky2 = polynomials(first, 1), polynomials(second, 1)
    out.check('example_leak_differs_only_in_constant',
              leaky[1] == leaky2[1] and leaky[0][:-1] == leaky2[0][:-1])
    for rates, (dens, _) in ((first, leaky), (second, leaky2)):
        a, b, r, u, e, f = rates
        out.check('example_constant',
                  dens[-1] == f * ((b + r) * (u + e) - r * e))
    for k in range(3):
        out.emit(f'example_den_{k + 1}', int(den[k]),
                 note=f'Leakless D, coefficient of z^{3 - k}')
        out.emit(f'example_num_{k + 1}', int(num[k]),
                 note=f'Leakless N_U, coefficient of z^{2 - k}')
    for name, value in zip(('b', 'r', 'u', 'e'), second[1:5]):
        out.emit(f'example_{name}', value, note=f'Second rate vector, {name}')
    out.emit('example_const_1', int(leaky[0][-1]), note='D(0), h = 1, first')
    out.emit('example_const_2', leaky2[0][-1], note='D(0), h = 1, second')


def slot_formula(m, q):
    return 2 * m * m + 2 * m + 3 + (m + 1) * q


def param_formula(m, q, t, c):
    return 2 + 5 * m + q + (m - 1) + 2 * (m - 1)**2 - t - c


def main() -> None:
    out = Emitter()
    results = []
    squares = {}
    for m in range(1, 5):
        for version in ('A', 'B'):
            r = check(m, version, 0, set(), set())
            squares[(m, version)] = r
            results.append(r)
    grid_m = 3
    for m in range(1, grid_m + 1):
        for s in range(1, 2 * m + 1):
            for d in range(max(0, m - 1 - s), m + 1):
                version = 'A' if d == m else 'B'
                t = 0 if d == m else m - 1 - d
                q, c = divmod(s - t, m)
                rng = Random(100 * m + 10 * s + d)
                omitted = set(rng.sample(range(m - 1), t))
                skipped = set(rng.sample(range(2 * (m - 1)**2), c))
                r = check(m, version, q, omitted, skipped)
                out.check(f'grid_{m}_{s}_{d}', (r['s'], r['d']) == (s, d))
                results.append(r)

    out.check('all_rank_patterns', all(r['ok'] for r in results))
    for r in results:
        q = r['n'] - 2 * r['m'] - 2
        out.check('slot_formula', r['slots'] == slot_formula(r['m'], q))
        out.check('excess_identity', r['slots'] - r['p'] == r['s'])
    for m in range(1, 5):
        a, b = squares[(m, 'A')], squares[(m, 'B')]
        out.check(f'square_{m}', (a['s'], b['s'], a['d'], b['d'])
                  == (0, 0, m, m - 1))
        out.check(f'square_opt_{m}', (a['n_opt'], b['n_opt']) == (m, m - 1))
        out.check(f'square_cross_{m}', a['n_cross'] == 2 * (m - 1)**2)
        out.check(f'square_p_{m}',
                  a['p'] == param_formula(m, 0, 0, 0) == b['p'])

    triples = {(r['m'], r['s'], r['d']) for r in results}
    out.emit('checks_total', len(results),
             note='Witness instances checked exactly')
    out.emit('triples_distinct', len(triples),
             note='Distinct (m, s, d) triples realized')
    out.emit('grid_m_max', grid_m, note='Largest m in the full (s, d) grid')
    out.emit('square_m_max', 4, note='input_param: largest square m checked')
    a2, b2 = squares[(2, 'A')], squares[(2, 'B')]
    out.emit('pair_vertices', a2['n'], note='Vertices of the m = 2 pair')
    out.emit('pair_params', a2['p'], note='Parent rates p of the m = 2 pair')
    out.emit('pair_edges', a2['p'] - 1, note='Surviving edge rates')
    out.emit('pair_rank_a', a2['lrank'], note='Leakless rank, version A')
    out.emit('pair_rank_b', b2['lrank'], note='Leakless rank, version B')
    rows = []
    for m in range(1, 5):
        a, b = squares[(m, 'A')], squares[(m, 'B')]
        rows.append(f'{m} & {a["n"]} & {a["p"]} & {a["lrank"]} & {a["d"]} '
                    f'& {b["lrank"]} & {b["d"]} \\\\')
    out.emit_table('square_rows', '\n'.join(rows))
    known_models(out)
    one_input_example(out)
    out.save()


if __name__ == '__main__':
    main()
