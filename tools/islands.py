#!/usr/bin/env python3
"""Exact dodecagon solutions, with one large component and a list of triangles.

Inputs are rational multiples of L=(2-sqrt(3))/sqrt(6) in the open interval
(0,1/3). Keep the order, including duplicates. Omit values for a connected
part. Lean proves this for real multiples as well.
"""
import argparse
from fractions import Fraction as Q
import json
from math import lcm
from pathlib import Path

from exact import Field, cycle
from family import B, C, D, PARTNER, along, cap, reflected, strip
from route import read
from verify import require, scale, verify


def point(t, u):
    return along(along(C, B, t-2*u), along(C, D, t+2*u), Q(1, 2))


def cuts(xs):
    n = len(xs)
    step = Q(1, 15*(n+1))
    for i, x in enumerate(xs, 1):
        t, u = Q(1, 3)+i*step, x/2
        h = min(u, step/2)
        yield t-h, t, (point(t-h, 0), point(t, -u), point(t, u))


def finish(d, triangles, groups, family):
    """Clear denominators and reconstruct the auxiliary collinear triples."""
    m = lcm(*(x.denominator for t in triangles for p in t for x in p))
    d.pop('walk', None)
    d['family'] = family
    d['den'] *= m
    d['vertices'] = [scale(m, p) for p in d['vertices']]
    for move in d['moves']:
        move['offset'] = scale(m, move['offset'])
    d['prototype'] = [[tuple(int(x*m) for x in p) for p in t] for t in triangles]
    d['groups'] = groups
    F = Field(3)
    edges = [e for g in d['moves'] for t in d['prototype'] for e in cycle(F.transport(g, t))]
    d['joins'] = F.split(edges+[(q, p) for p, q in cycle(d['vertices'])])
    return d


def construct(values):
    xs = list(map(Q, values))
    require(all(0 < x < Q(1, 3) for x in xs), 'diameter scales must lie in (0,1/3)')
    d, F = read(12), Field(3)
    family = {'mode': 'islands', 'scales': list(map(str, xs))}
    old = [tuple(map(tuple, t)) for t in d['prototype']]
    if not xs:
        d.pop('walk')
        d['family'] = family
        return d
    right, apex, left = old[39]
    require(apex == C, 'unexpected triangle 39')
    _, b, c = cap(Q(2, 5))
    keep = [(b, left, right), (right, c, b)]
    extra = []
    prev = 0
    for low, high, tri in cuts(xs):
        keep += strip(prev, low) if prev else [cap(low)]
        _, l0, r0 = cap(low)
        _, l1, r1 = cap(high)
        x, y, z = tri
        keep += [(l0, l1, y), (l0, y, x), (x, z, r0), (r0, z, r1)]
        island = reflected(d, F, tri)
        for i, j in enumerate(PARTNER):
            require({F.move(d['moves'][i], p) for p in island} ==
                    {F.move(d['moves'][j], p) for p in tri}, 'triangle exchange failed')
        extra.append(island)
        prev = high
    keep += strip(prev, Q(2, 5))
    groups = d['groups'][:]
    lo = 0
    for i, count in enumerate(groups):
        if lo <= 39 < lo+count:
            groups[i] += len(keep)-1
            break
        lo += count
    triangles = old[:39] + keep + old[40:] + extra
    require(all(F.side(*t) > 0 for t in triangles), 'nonpositive triangle')
    return finish(d, triangles, groups+[1]*len(xs), family)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('values', nargs='*', type=Q)
    parser.add_argument('-o', '--out', type=Path)
    args = parser.parse_args()
    d = construct(args.values)
    print(verify(d))
    if args.out:
        args.out.write_text(json.dumps(d, separators=(',', ':'))+'\n')


if __name__ == '__main__':
    main()
