#!/usr/bin/env python3
"""Exact routes in a closed part. Triangle and copy indices start at zero.

Use two triangle numbers for a route between centroids. The optional integer
barycentric weights give arbitrary rational barycentric points of these faces.
Output coordinates use ((a+b*sqrt(d))/den, (c+e*sqrt(d))*s/den), as in the
input, with s^2=(h[0]+h[1]*sqrt(d))/g and an adjusted common denominator.
"""
import argparse
import json
from math import lcm

from connected import CASES, ROOT, layers
from exact import Field, cycle
from verify import require, scale


def read(n):
    return json.loads((ROOT/'connected'/(CASES[n]+'.json')).read_text())


def graph(d):
    faces = [set(map(tuple, t)) for t in d['prototype']]
    return [[j for j, t in enumerate(faces) if i != j and not s.isdisjoint(t)]
            for i, s in enumerate(faces)]


def bfs(adj, start):
    queue, prev, steps = [start], {start: None}, {start: 1}
    for i in queue:
        for j in adj[i]:
            if j not in prev:
                prev[j], steps[j] = i, steps[i]+1
                queue.append(j)
    require(len(prev) == len(adj), 'unreachable triangle')
    return prev, steps


def weigh(tri, weights, den):
    require(min(weights) >= 0 and sum(weights) > 0, 'need nonnegative weights with positive sum')
    return tuple(sum(w*x for w, x in zip(weights, col))*(den//sum(weights)) for col in zip(*tri))


def route(d, adj, start, end, copy=0, a=(1, 1, 1), b=(1, 1, 1)):
    require(0 <= start < len(adj) and 0 <= end < len(adj), 'face out of range')
    require(0 <= copy < d['k'], 'copy out of range')
    F, m = Field(d['d']), d['moves'][copy]
    prev, steps = bfs(adj, start)
    indices = []
    i = end
    while i is not None:
        indices.append(i)
        i = prev[i]
    indices.reverse()
    require(len(indices) == steps[end], 'wrong length')
    cells = [[F.move(m, p) for p in d['prototype'][i]] for i in indices]
    den = lcm(2, sum(a), sum(b))
    points = [weigh(cells[0], a, den)]
    for t, u in zip(cells, cells[1:]):
        common = sorted(set(t) & set(u))
        require(len(common) in [1, 2], 'bad contact')
        points.append(weigh(common, [1]*len(common), den))
    points.append(weigh(cells[-1], b, den))
    # Both endpoints of segment i are in the closed triangle at indices[i].
    for t, x, y in zip(cells, points, points[1:]):
        tri = [scale(den, p) for p in t]
        if m['flip']:
            tri.reverse()
        require(F.side(*tri) > 0 and all(F.side(u, v, p) >= 0
                for u, v in cycle(tri) for p in (x, y)), 'segment leaves triangle')
    return dict(n=d['n'], copy=copy, d=d['d'], h=d['h'], g=d['g'], den=d['den']*d['m']*den,
                segments=len(indices), triangles=indices, points=points)


def audit():
    for n in CASES:
        d = read(n)
        adj, bound = graph(d), layers(d)[2]
        m = len(adj)
        worst, a, b = max((v, i, j) for i in range(m) for j, v in bfs(adj, i)[1].items() if i < j)
        require(worst <= bound, 'long chain')
        for copy in range(d['k']):
            require(route(d, adj, a, b, copy)['segments'] == worst, 'path mismatch')
        route(d, adj, a, a, 0, (0, 0, 1), (1, 4, 3))
        print(f'{n}-gon: {m*(m-1)//2} unordered pairs of different faces, '
              f'maximum {worst} faces along a shortest shared-vertex chain. '
              f'Checked {a} to {b} in all {d["k"]} copies.')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('n', nargs='?', type=int, choices=CASES)
    p.add_argument('start', nargs='?', type=int)
    p.add_argument('end', nargs='?', type=int)
    p.add_argument('--copy', type=int, default=0)
    p.add_argument('--a', nargs=3, type=int, default=(1, 1, 1))
    p.add_argument('--b', nargs=3, type=int, default=(1, 1, 1))
    p.add_argument('--audit', action='store_true')
    args = p.parse_args()
    if args.audit:
        return audit()
    if None in (args.n, args.start, args.end):
        p.error('supply n, start and end, or use --audit')
    d = read(args.n)
    print(json.dumps(route(d, graph(d), args.start, args.end, args.copy, args.a, args.b)))


if __name__ == '__main__':
    main()
