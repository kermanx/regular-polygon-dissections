#!/usr/bin/env python3
"""Secondary exact verification, independent of Lean's ray-count proof.

Use only the Python standard library. Test containment and every pair of
triangles by separating axes, compare shoelace areas, then audit the seams.
"""
from collections import Counter
from fractions import Fraction
from functools import cmp_to_key
from itertools import combinations, accumulate
import json

from exact import Field, add, sub, cycle
from generate import ROOT, code


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def scale(t, a):
    return tuple(t*x for x in a)


def point(data):
    require(len(data) == 4 and all(type(x) is int for x in data), 'bad coordinate')
    return tuple(data)


def outside(F, left, right):
    return any(all(F.side(a, b, v) <= 0 for v in right) for a, b in cycle(left))


def shared_segment(F, first, second):
    """Positive length of intersection of collinear edges, in either direction."""
    for a, b in cycle(first):
        for c, d in cycle(second):
            if F.side(a, b, c) or F.side(a, b, d):
                continue
            i = 0 if a[:2] != b[:2] else 2
            def lt(x, y):
                return F.sign(sub(x, y)[i:i+2]) < 0
            u, v = (a, b) if lt(a, b) else (b, a)
            w, z = (c, d) if lt(c, d) else (d, c)
            if lt(u, z) and lt(w, v):
                return True
    return False


def contact(F, first, second):
    # For closed triangles with disjoint interiors, any intersection
    # contains a vertex of at least one of the two triangles.
    def has_vertex(a, b):
        return any(all(F.side(x, y, p) >= 0 for x, y in cycle(a)) for p in b)
    return has_vertex(first, second) or has_vertex(second, first)


def plausible_pairs(F, items, touching=False):
    """Sweep exact interval bounds. A discarded pair has a separating axis."""
    def compare(a, b):
        return F.sign(sub(a, b))
    key = cmp_to_key(compare)
    def bounds(triangle):
        xs, ys = (sorted([p[i:i+2] for p in triangle], key=key) for i in (0, 2))
        return xs[0], xs[-1], ys[0], ys[-1]
    boxes = [bounds(t) for t in items]
    active = []
    min_sign = 0 if touching else 1
    for j in sorted(range(len(boxes)), key=lambda i: key(boxes[i][0])):
        x0, _, y0, y1 = boxes[j]
        active = [i for i in active if compare(boxes[i][1], x0) >= min_sign]
        for i in active:
            if compare(y1, boxes[i][2]) >= min_sign and compare(boxes[i][3], y0) >= min_sign:
                yield i, j
        active.append(j)


def components(F, triangles, adjacent=shared_segment):
    parent = list(range(len(triangles)))
    def root(i):
        while i != parent[i]:
            i = parent[i]
        return i
    for i, j in plausible_pairs(F, triangles, touching=True):
        if adjacent(F, triangles[i], triangles[j]):
            parent[root(i)] = root(j)
    return {frozenset(j for j in range(len(parent)) if root(j) == root(i))
            for i in range(len(parent))}


def grid_counts(rows, diagonal):
    """Count solid and blank regions with an exterior layer of blank cells."""
    require(rows and rows[0] and all(len(r) == len(rows[0]) and set(r) <= set('#.') for r in rows),
            'invalid mask')
    border = '.'*(len(rows[0])+2)
    grid = [border] + ['.'+row+'.' for row in rows] + [border]
    cells = {(x, y) for y, row in enumerate(grid) for x in range(len(row))}
    groups = 0
    while cells:
        groups += 1
        stack = [cells.pop()]
        while stack:
            x, y = stack.pop()
            for u in range(x-1, x+2):
                for v in range(y-1, y+2):
                    if not diagonal and u != x and v != y:
                        continue
                    if (u, v) in cells and grid[v][u] == grid[y][x]:
                        cells.remove((u, v))
                        stack.append((u, v))
    return 10 + 2*(groups-1)


def check_closed_components(F, data, proto, partition):
    chunks = components(F, proto, contact)
    if data['n'] == 10:
        require(len(chunks) == 9, 'wrong closed component count')
        return len(chunks)
    family = data.get('family')
    if family and family['mode'] == 'mask':
        rows = family['rows']
        require(len(chunks) == grid_counts(rows, True), 'wrong mask point contacts')
        require(len(partition) == grid_counts(rows, False), 'wrong mask interior count')
        return len(chunks)
    sizes = [Fraction(q) for q in family.get('scales', [])] if family else []
    islands = family and family['mode'] == 'islands'
    if islands:
        require(len(chunks) == 1 + len(sizes), 'unexpected island count')
        require(all(t < Fraction(1, 3) for t in sizes), 'island too large')
    else:
        require(chunks == partition, 'unexpected point contact in dodecagon')
        require(sorted(set(sizes)) == sizes, 'unordered or repeated scales')
    if family and family['mode'] == 'cube':
        v = list(map(Fraction, family['coordinates']))
        n = len(v)
        require(all(0 <= x <= 1 for x in v), 'invalid cube coordinate')
        require(len(sizes) == n and all(
            8*n*t == 4*i + 1 + v[-1-i] for i, t in enumerate(sizes)),
            'wrong cube scales')
    for t in sizes:
        require(0 < t <= Fraction(1, 2) and
                (t < Fraction(1, 2) or family['mode'] == 'cap'), 'invalid scale')
    # Each distance obtains its maximum on vertices: use convexity in
    # each argument, over each pair of the triangles in the component.
    # The squared reference side length L^2 is (7 - 4 sqrt(3)) / 6.
    ref = scale(Fraction(data['den']**2, 6), (7, -4))
    def square(r):
        return scale(r*r, ref)
    def diam2(chunk):
        pts = set(p for i in chunk for p in proto[i])
        best = (0, 0)
        for a, b in combinations(pts, 2):
            v = sub(a, b)
            sq = add(F.mul(v[:2], v[:2]), F.mul(v[2:], v[2:]))
            if F.sign(sub(sq, best)) > 0:
                best = sq
        return best
    ordered = [diam2(c) for c in sorted(chunks, key=min)]
    if islands:
        require(F.sign(sub(ordered[0], (data['den']**2, 0))) >= 0, 'small mainland')
        require(ordered[1:] == list(map(square, sizes)), 'wrong island diameters')
        count = len(sizes)
        require(all(frozenset([i]) in chunks for i in range(len(proto)-count, len(proto))),
                'missing triangular island')
        return len(ordered)
    if family and family['mode'] == 'marks':
        v = list(map(Fraction, family['coordinates']))
        n = len(v)
        require(all(0 <= x <= 1 for x in v), 'invalid mark coordinate')
        step = Fraction(1, 32768*(n+1)**2)
        expected = [((2*step*data['den']*(3*j+1+x))**2, 0)
                    for j, x in enumerate(v) for _ in range(2)]
        require(ordered[10:] == expected, 'wrong mark diameters')
        require(all(F.sign(sub(x, square(Fraction(1, 2)))) >= 0 for x in ordered[:10]),
                'mark damaged a large component')
        return len(ordered)
    require(len(ordered) == 10 + len(sizes), 'wrong component count')
    require(all(F.sign(sub(x, square(Fraction(1, 2)))) >= 0 for x in ordered[:10]),
            'unrequested small component')
    require(ordered[10:] == [square(q) for q in sizes], 'wrong component diameter')
    return len(ordered)


def check_formulas(F, data, rot, connected=False):
    """Check the compact formulas on three affinely independent points.

    Work in the output grid throughout. The decagon offset is half the
    second unit vertex. The dodecagon offset is (1/2,-1/2).
    """
    n, den, m = (data[k] for k in ('n', 'den', 'm'))
    a = {5: 1, 10: 2, 12: 4}[n]

    def divide(v, divisor):
        require(all(u % divisor == 0 for u in v), 'inexact division')
        return tuple(u // divisor for u in v)

    offset = (divide(data['vertices'][2], 2) if n == 10 else
              (den*m//2, 0, -den*m//2, 0))
    if connected and n == 10:
        # Clockwise by one vertex followed by half a unit to the right.
        offset = divide(data['vertices'][0], 2)
        rot = dict(matrix=[(2, 2), (5, -1), (-8, 0), (2, 2)], offset=(0, 0, 0, 0))
    if n == 5:
        # Rotate by two vertex steps, then translate by one quarter of
        # the difference of the first and last unit vertices.
        offset = divide(sub(data['vertices'][0], data['vertices'][-1]), 4)
    for i, M in enumerate(data['moves']):
        f, r = divmod(i//2, a)
        require(type(M['flip']) is bool and M['flip'] == bool(f), 'incorrect reflection')
        for p in [(0, 0, 0, 0), (den, 0, 0, 0), (0, 0, den, 0)]:
            q = F.move(rot, p)
            if n == 5:
                q = divide(F.move(rot, q), m)
            q = add(q, offset) if i % 2 else scale(m, p)
            for _ in range(r):
                q = scale(-1, q) if n == 10 else scale(-1, q[2:]) + q[:2]
            if f:
                q = q[:2] + scale(-1, q[2:])
                if n == 12:
                    q = divide(F.move(rot, q), m)
            require(F.move(M, p) == q, f'wrong placement formula at index {i}')


def verify(data, *, connected=False):
    n, k, D, m, g, den = (data[x] for x in ['n', 'k', 'd', 'm', 'g', 'den'])
    h = tuple(data['h'])
    require(all(type(u) is int for u in (n, k, D, m, g, den, *h)), 'non-integer parameter')
    member = data.get('family')
    if connected:
        require(not member and (n, k, den) in [(5, 4, 32), (10, 8, 80), (12, 16, 24)], 'wrong connected grid')
    elif member:
        require((n, k) == (12, 16) and den % 24 == 0, 'wrong family grid')
    else:
        require((n, k, den) in [(10, 8, 16), (12, 16, 24)], 'unexpected dimensions')
    # Codes for a turn of 2 pi/n in coordinates (x,y/s).
    constants = {
        5: (5, 8, 8, (5, -1), [(-2, 2), (0, -2), (4, 4), (-2, 2)]),
        10: (5, 8, 8, (5, -1), [(2, 2), (-5, 1), (8, 0), (2, 2)]),
        12: (3, 2, 1, (1, 0), [(0, 1), (-1, 0), (1, 0), (0, 1)]),
    }
    require((D, m, g, h) == constants[n][:4] and den > 0, 'incorrect metric')
    F = Field(D)
    rot = dict(matrix=constants[n][4], offset=(0, 0, 0, 0))
    verts = [point(p) for p in data['vertices']]
    require(len(set(verts)) == len(verts) == n and verts[0] == (den*m, 0, 0, 0),
            'incorrect vertex table')
    for a, b in cycle(verts):
        require(F.move(rot, a) == scale(m, b), 'incorrect angular step')
        require(all(F.side(a, b, v) >= 0 for v in verts), 'nonconvex boundary')
    L = data['outline']
    sequence = [L['bot']] + L['right'] + [L['top']] + L['left'][::-1]
    require(sequence == [(L['bot']+i) % n for i in range(n)], 'wrong boundary order')
    require(len(data['moves']) == k > 0, 'wrong number of copies')
    proto = [tuple(map(point, t)) for t in data['prototype']]
    require(proto and all(len(t) == 3 and F.side(*t) == 1 for t in proto),
            'degenerate prototype')
    groups = data['groups']
    require(all(type(v) is int and v > 0 for v in groups) and sum(groups) == len(proto),
            'bad group sizes')
    if member and member['mode'] == 'islands':
        size = len(member['scales'])
        require(len(groups) == 91+size, 'wrong number of interior components')
        require(len(proto) == (153+7*size if size else 151), 'wrong island triangulation')
    elif member and member['mode'] in ('marks', 'mask'):
        require(n == 12 and len(groups) >= 10, 'unexpected window groups')
    elif member:
        size = len(member['scales'])
        require(len(groups) == 10 + size, 'unexpected group count')
        require(member['mode'] in ['cap', 'bands', 'cube'] and
                (member['mode'] != 'cap' or size == 1), 'wrong family mode')
        require(len(proto) == 17 + 4*size,
                'unexpected family triangle count')
    elif not connected:
        require((n, len(proto), len(groups)) in [(10, 31, 24), (12, 17, 10)],
                'unexpected triangle or component count')
    starts = [0] + list(accumulate(groups))
    partition = {frozenset(range(i, j)) for i, j in zip(starts, starts[1:])}
    require(partition == components(F, proto), 'wrong grouping by shared segments')
    require(len(groups) == len(partition), 'duplicate group')
    def inner(x, y, u, v):
        return add(scale(g, F.mul(x, u)), F.mul(h, F.mul(y, v)))
    cells = []
    for i, M in enumerate(data['moves']):
        a, b, c, d = M['matrix']
        point(M['offset'])
        require(all(len(t) == 2 and all(type(v) is int for v in t) for t in M['matrix']),
                'non-integer matrix')
        require(inner(a, c, a, c) == (g*m*m, 0) and
                inner(b, d, b, d) == scale(m*m, h) and
                inner(a, c, b, d) == (0, 0), f'non-isometry at {i}')
        det = sub(F.mul(a, d), F.mul(b, c))
        require(det == ((-1 if M['flip'] else 1)*m*m, 0), 'wrong orientation')
        cells.extend(F.transport(M, t) for t in proto)
    check_formulas(F, data, rot, connected)
    for t in cells:
        require(F.side(*t) == 1, 'degenerate cell')
        require(all(F.side(a, b, p) >= 0 for a, b in cycle(verts) for p in t),
                'triangle outside target')
    for i, j in plausible_pairs(F, cells):
        require(outside(F, cells[i], cells[j]) or outside(F, cells[j], cells[i]),
                f'interior collision of cell {i} and cell {j}')
    if connected:
        closed_count = len(components(F, proto, contact))
        require(closed_count == 1, 'disconnected prototype')
    else:
        closed_count = check_closed_components(F, data, proto, partition)
    def twice_area(poly):
        total = (0, 0)
        for a, b in cycle(poly):
            total = add(total, F.cross(a, b))
        return total
    area = (0, 0)
    for t in proto:
        area = add(area, twice_area(t))
    require(scale(k*m*m, area) == twice_area(verts), 'unequal total area')
    joins = [tuple(map(point, t)) for t in data['joins']]
    require(all(F.side(*t) == 0 for t in joins), 'noncollinear seam')
    edges = [e for t in (cells + joins) for e in cycle(t)] + [(b, a) for a, b in cycle(verts)]
    require(Counter(edges) == Counter((b, a) for a, b in edges), 'unmatched edge')
    N = len(cells)
    closed = 'closed component' if closed_count == 1 else 'closed components'
    return (f'{n} sides, {k} copies, {len(proto)} triangles per copy, '
            f'{closed_count} {closed}, {len(groups)} interior components. '
            f'Checked {N} triangles, '
            f'{N*(N-1)//2} pairs, exact area and {len(edges)} directed edges.')


def main():
    files = sorted((ROOT/'certificates').glob('*.json'))
    require([p.stem for p in files] == ['Decagon', 'Dodecagon'], 'missing or extra certificates')
    for src in files:
        data = json.loads(src.read_text())
        require(data['n'] == {'Decagon': 10, 'Dodecagon': 12}[src.stem], 'wrong certificate')
        target = ROOT/'Dissections'/(src.stem+'Data.lean')
        require(target.read_text() == code(data, src.stem), f'{src.stem} data mismatch')
        print(src.stem, verify(data))


if __name__ == '__main__':
    main()
