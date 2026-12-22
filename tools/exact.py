"""Exact operations for planar quadratic coordinates, using Python integers only."""
from collections import Counter, defaultdict
from math import gcd
from functools import cmp_to_key


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def cycle(points):
    return list(zip(points, points[1:] + points[:1]))


class Field:
    def __init__(self, D):
        self.D = D

    def mul(self, x, y):
        a, b = x
        c, d = y
        return a*c + self.D*b*d, a*d + b*c

    def sign(self, pair):
        a, b = pair
        if a == b == 0:
            return 0
        if a >= 0 and b >= 0:
            return 1
        if a <= 0 and b <= 0:
            return -1
        q = a*a - self.D*b*b
        return ((q > 0) - (q < 0)) * (1 if a > 0 else -1)

    def cross(self, p, q):
        return sub(self.mul(p[:2], q[2:]), self.mul(p[2:], q[:2]))

    def side(self, a, b, p):
        return self.sign(self.cross(sub(b, a), sub(p, a)))

    def move(self, motion, p):
        a, b, c, d = motion['matrix']
        def dot(u, v):
            return add(self.mul(u, p[:2]), self.mul(v, p[2:]))
        return add(dot(a, b) + dot(c, d), motion['offset'])

    def transport(self, motion, tri):
        a, b, c = (self.move(motion, p) for p in tri)
        return (a, c, b) if motion['flip'] else (a, b, c)

    def line_key(self, p, q):
        """Primitive integer code for the slope and intercept in Q(sqrt(D))."""
        d = sub(q, p)
        x, y = d[:2], d[2:]
        if x == (0, 0):
            return (0, *p[:2])
        conjugate = (x[0], -x[1])
        norm = x[0]**2 - self.D*x[1]**2
        m = self.mul(y, conjugate)
        k = sub((norm*p[2], norm*p[3]), self.mul(p[:2], m))
        raw = (norm, *m, *k)
        unit = gcd(*raw) * (1 if norm > 0 else -1)
        return (1, *(v//unit for v in raw))

    def split(self, edges):
        """Split unmatched edges into common subsegments by collinear triples."""
        counts = Counter(edges)
        counts -= Counter((b, a) for a, b in edges)
        # Only endpoints of unmatched edges on the same support can
        # affect cancellation there. The final multiset check is exact.
        lines = defaultdict(set)
        for a, b in counts:
            lines[self.line_key(a, b)].update([a, b])
        def between(a, b):
            i = 0 if a[:2] != b[:2] else 2
            order = self.sign(sub(b, a)[i:i+2])
            def cmp(x, y):
                return self.sign(sub(x, y)[i:i+2]) * order
            points = [p for p in lines[self.line_key(a, b)] if cmp(a, p) < 0 and cmp(p, b) < 0 and
                      self.side(a, b, p) == 0]
            return sorted(points, key=cmp_to_key(cmp))
        joins = []
        for a, b in sorted(counts.elements()):
            for mid in between(a, b):
                joins.append((a, mid, b))
                a = mid
        final = Counter(edges + [e for t in joins for e in cycle(t)])
        if any(final[e] != final[e[::-1]] for e in final):
            raise ValueError('uncancelled edges')
        return joins
