#!/usr/bin/env python3
"""Rebuild the finite search, using integer coordinates and Lean’s bundled SAT solver.

This is a compact exact reimplementation of the search for the two successful
motion systems. It enumerates their line arrangements and solves an exact
cover problem from scratch. No certificate is read by the search. The
optional comparison then locates the supplied solution in that search space.
The first exact cover need not be the final, simplified solution.

A homogeneous point or line is a triple in Z[sqrt(D)]. Each element of the
ring is an integer pair. Points have positive last coordinate. Lines are
normalised for comparison, but supporting half-planes keep their orientation.
"""
from argparse import ArgumentParser
from itertools import combinations
from shutil import which
import subprocess
from functools import reduce
from math import gcd
from pathlib import Path
import json

from exact import Field, add, sub, cycle

ZERO = (0, 0)
ONE = (1, 0)
ORIGIN = (ZERO, ZERO, ONE)
EAST = (ONE, ZERO, ONE)


def scale(k, u):
    return (k*u[0], k*u[1])


def combine(p, q):
    return tuple(add(x, y) for x, y in zip(p, q))


def total(points):
    # A weighted barycentre, with strictly positive weights.
    return reduce(combine, points)


class Geometry(Field):
    def __init__(self, n):
        if n == 10:
            super().__init__(5)
            self.turn = ((2, 2), (-5, 1), (8, 0), (2, 2), ZERO, ZERO, 8)
            self.shift = ((-1, 1), (2, 2))
            self.order, self.depth = 2, 2
        elif n == 12:
            super().__init__(3)
            self.turn = ((0, 1), (-1, 0), (1, 0), (0, 1), ZERO, ZERO, 2)
            self.shift = (ONE, (-1, 0))
            self.order, self.depth = 4, 1
        else:
            raise ValueError('use 10 or 12')
        self.n = n
        a, b, c, d, _, _, m = self.turn
        e, f = self.shift
        self.R = (a, b, c, d, e, f, m)
        # The adjugate of the homogeneous matrix gives the inverse.
        self.back = (scale(m, d), scale(-m, b), scale(-m, c), scale(m, a),
                     sub(self.mul(b, f), self.mul(d, e)),
                     sub(self.mul(c, e), self.mul(a, f)), m*m)

        self.vertices = [EAST]
        for _ in range(1, n):
            self.vertices.append(self.normal(self.apply(self.turn, self.vertices[-1])))
        if self.normal(self.apply(self.turn, self.vertices[-1])) != EAST:
            raise ArithmeticError('the unit turn should have order n')
        v = self.vertices
        self.outer = [self.cross3(p, q) for p, q in cycle(v)]
        # Use the true midpoint, accounting for the homogeneous denominators.
        i = 2 if n == 10 else 0
        u, w = v[i], v[i+1]
        mid = tuple(add(scale(w[2][0], z), scale(u[2][0], t)) for z, t in zip(u, w))
        self.wedge = ([ORIGIN, *v[:3], self.normal(mid)] if n == 10 else
                      [ORIGIN, self.normal(mid), v[1], v[2]])
        self.group = []
        j = (ONE, ZERO, ZERO, ONE)
        for i in range(self.order):
            x, y, z, w = j
            self.group.append((*j, ZERO, ZERO, 1))
            if n == 10:
                self.group.append((x, y, scale(-1, z), scale(-1, w), ZERO, ZERO, 1))
                j = tuple(scale(-1, u) for u in j)
            else:
                def row(r, s):
                    return sub(self.mul(a, r), self.mul(b, s)), sub(self.mul(c, r), self.mul(d, s))
                A, C = row(x, z)
                B, D = row(y, w)
                self.group.append((A, B, C, D, ZERO, ZERO, m))
                j = (scale(-1, z), scale(-1, w), x, y)
        self.coarse, self.fine = self.arrangements()

    def normal(self, triple, line=False):
        u = next(v for v in triple if v != ZERO) if line else triple[2]
        if u == ZERO:
            raise ArithmeticError('intersection at infinity')
        t = [self.mul(v, (u[0], -u[1])) for v in triple]
        k = gcd(*(a for v in t for a in v))
        if (next(v[0] for v in t if v != ZERO) if line else t[2][0]) < 0:
            k = -k
        return tuple((a//k, b//k) for a, b in t)

    def cross3(self, p, q):
        return tuple(sub(self.mul(p[i], q[j]), self.mul(p[j], q[i]))
                     for i, j in [(1, 2), (2, 0), (0, 1)])

    def side3(self, line, p):
        x, y = self.mul(line[0], p[0])
        u, v = self.mul(line[1], p[1])
        a, b = line[2]
        z = p[2][0]
        return self.sign((x+u+z*a, y+v+z*b))

    def apply(self, motion, p):
        a, b, c, d, e, f, m = motion
        x, y, z = p
        def dot(u, v, w):
            return add(add(self.mul(u, x), self.mul(v, y)), self.mul(w, z))
        return dot(a, b, e), dot(c, d, f), scale(m, z)

    def pull(self, motion, line):
        a, b, c, d, e, f, m = motion
        x, y, z = line
        return (add(self.mul(x, a), self.mul(y, c)),
                add(self.mul(x, b), self.mul(y, d)),
                add(add(self.mul(x, e), self.mul(y, f)), scale(m, z)))

    def arrangements(self):
        seen = set()
        new = list(self.outer)
        for a, b, c, d, _, _, m in self.group[1::2]:
            row = (sub(a, (m, 0)), b, ZERO)
            new.append(row if any(v != ZERO for v in row) else (c, sub(d, (m, 0)), ZERO))
        for depth in range(self.depth+2):
            layer = []
            for l in new:
                ll = self.normal(l, True)
                if ll in seen:
                    continue
                signs = [self.side3(ll, p) for p in self.vertices]
                if min(signs) > 0 or max(signs) < 0:
                    continue
                for g in self.group:
                    q = self.normal(self.pull(g, ll), True)
                    if q not in seen:
                        layer.append(q)
                        seen.add(q)
            new = [self.pull(m, l) for l in layer for m in [self.R, self.back]]
            if depth == self.depth:
                coarse = sorted(seen)
        return coarse, sorted(seen)

    def split(self, poly, l):
        s = [self.side3(l, p) for p in poly]
        if min(s) >= 0 or max(s) <= 0:
            return [poly]
        left, right = [], []
        for i, p in enumerate(poly):
            if s[i-1]*s[i] < 0:
                inter = self.normal(self.cross3(self.cross3(poly[i-1], p), l))
                left.append(inter)
                right.append(inter)
            if s[i] <= 0:
                left.append(p)
            if s[i] >= 0:
                right.append(p)
        return [left, right]

    def partition(self, poly, lines):
        regions = [poly]
        for l in lines:
            regions = [r for s in regions for r in self.split(s, l)]
        return regions

    def key(self, p):
        if any(self.side3(l, p) < 0 for l in self.outer):
            return None
        if any(self.side3(l, self.apply(self.R, p)) < 0 for l in self.outer):
            return None
        key = 0
        for l in self.coarse:
            s = self.side3(l, p)
            if s == 0:
                raise ArithmeticError('sample on a coarse line')
            key = 2*key + (s > 0)
        return key

    def equations(self):
        rows, samples, table = set(), [], {}
        for region in self.partition(self.wedge, self.fine):
            p, row = total(region), []
            for g in self.group:
                v = self.apply(g, p)
                for q in [v, self.apply(self.back, v)]:
                    key = self.key(q)
                    if key is not None:
                        if key not in table:
                            table[key] = len(samples)
                            samples.append(q)
                        row.append(table[key])
            rows.add(tuple(sorted(row)))
        return sorted(rows), samples, table

    def compare(self, rows, samples, table):
        file = 'Decagon' if self.n == 10 else 'Dodecagon'
        data = json.loads((Path(__file__).resolve().parents[1]/'certificates'/(file+'.json')).read_text())
        def convert(p):
            return (tuple(p[:2]), tuple(p[2:]), (data['den'], 0))
        # Verify that the whole indicator is constant on each open
        # coarse cell. Only the boundary of a component matters here.
        from plates import outlines
        from fractions import Fraction
        lines = {self.normal(self.cross3(convert(a), convert(b)), True)
                 for ring in outlines(data) for a, b in cycle(ring)}
        if not lines.issubset(self.coarse):
            raise ArithmeticError('prototype cuts through a coarse cell')
        tris = [[self.cross3(a, b) for a, b in cycle(list(map(convert, t)))]
                for t in data['prototype']]
        def inside(p):
            return any(all(self.side3(l, p) >= 0 for l in tri) for tri in tris)
        selected = {i for i, p in enumerate(samples) if inside(p)}
        check_cover(rows, selected)
        # Integrate all of the selected closed cells with exact rational
        # coefficients. The common vertical scale cancels on both sides.
        def twice_area(polys):
            area = ZERO
            for poly in polys:
                for a, b in cycle(poly):
                    det = self.cross3(a, b)[2]
                    area = add(area, scale(Fraction(1, a[2][0]*b[2][0]), det))
            return area
        if twice_area(self.region(key) for key, i in table.items() if i in selected) != \
                twice_area(list(map(convert, t)) for t in data['prototype']):
            raise ArithmeticError('selected cells do not reproduce the exact area')
        print(f'All {len(lines)} supporting lines on the coarse grid. Exact areas agree.')
        return selected

    def region(self, key):
        # Reconstruct one solution cell as a convex polygon.
        p = self.vertices
        for i, line in enumerate(self.coarse):
            keep = 1 if key & (1 << (len(self.coarse)-1-i)) else -1
            cand = self.split(p, line)
            p = next(poly for poly in cand if keep*self.side3(line, total(poly)) > 0)
        return p


def check_cover(rows, selected):
    if not all(sum(v in selected for v in row) == 1 for row in rows):
        raise ArithmeticError('cover condition failed')


def solve_cover(rows, n):
    # Each row is a disjunction and each pair in the row is forbidden.
    # Keep repeated variables: a double occurrence forces the variable off.
    clauses = []
    for row in rows:
        clauses.append(tuple(v+1 for v in row))
        clauses.extend((-a-1, -b-1) for a, b in combinations(row, 2))
    dimacs = f'p cnf {n} {len(clauses)}\n'
    dimacs += ''.join(' '.join(map(str, c)) + ' 0\n' for c in clauses)
    binary = which('cadical')
    if not binary:
        prefix = subprocess.check_output(['lean', '--print-prefix'], text=True).strip()
        binary = str(Path(prefix)/'bin'/'cadical')
    result = subprocess.run([binary, '-q'], input=dimacs, text=True, stdout=subprocess.PIPE)
    if result.returncode != 10:
        raise RuntimeError('CaDiCaL did not return SAT, status ' + str(result.returncode))
    selected = {int(x)-1 for line in result.stdout.splitlines() if line.startswith('v ')
                for x in line.split()[1:] if int(x)>0}
    check_cover(rows, selected)
    return selected


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('n', choices=[10, 12], type=int)
    p.add_argument('--compare', action='store_true', help='also test the supplied prototype')
    p.add_argument('--out', type=Path, help='save a first unsimplified exact solution')
    args = p.parse_args()
    geom = Geometry(args.n)
    print(f'{args.n} sides, {len(geom.coarse)} coarse and {len(geom.fine)} refined lines.',flush=True)
    rows, samples, table = geom.equations()
    print(f'{len(samples)} unknowns, {len(rows)} exact-one equations.', flush=True)
    chosen = solve_cover(rows, len(samples))
    print(f'First exact cover found with {len(chosen)} cells.', flush=True)
    if args.compare:
        supplied = geom.compare(rows, samples, table)
        print(f'Supplied solution also satisfies every equation, with {len(supplied)} cells.')
    if args.out:
        data = dict(n=args.n, d=geom.D, cells=[geom.region(key) for key, i in table.items() if i in chosen])
        args.out.write_text(json.dumps(data, separators=(',', ':'))+'\n')


if __name__ == '__main__':
    main()
