#!/usr/bin/env python3
"""Build and check a window pattern from an ASCII mask or a row of length marks.

Read a rectangular grid of # and . from top to bottom. All arithmetic is
in Q(sqrt(3)). The two halves of the exchange triangle are constructed
by exact reflections, including its cut-out boundaries.
"""
import argparse
from fractions import Fraction as Q
from itertools import groupby
from math import lcm
from pathlib import Path
import json
from exact import Field, cycle, add, sub
from family import base, B, A, C, D, E, F, along, PARTNER
from verify import require, verify, components, scale

K = Field(3)
H = base()['moves'][12]


def reflect(p):
    return scale(Q(1, 2), K.move(H, p))


def twin(p):
    # Reflection in the image of the bisector of angle BCD.
    return sub(add(C, reflect(C)), reflect(p))


CENTER = reflect(along(C, along(B, D, Q(1, 4)), Q(2, 5)))
HALF = Q(1, 160)  # The circumscribed disk has radius sqrt(2)/160 < L/12.


def local(x, y):
    return add(CENTER, (24*x, 0, 24*y, 0))


def div(x, y):
    """Field division using the conjugate denominator."""
    a, b = y
    return scale(Q(1) / (a*a - 3*b*b), K.mul(x, (a, -b)))


def clip(poly, a, b):
    out = []
    for p, q in cycle(poly):
        l, r = (K.cross(sub(b, a), sub(x, a)) for x in (p, q))
        if K.sign(l) >= 0:
            out.append(p)
        if K.sign(l)*K.sign(r) == -1:
            t = div(l, sub(l, r))
            v = sub(q, p)
            out.append(add(p, K.mul(t, v[:2]) + K.mul(t, v[2:])))
    return out


def rect(x0, x1, y0, y1):
    return [local(x0, y0), local(x1, y0), local(x1, y1), local(x0, y1)]


def frame():
    # In the image of the exchange triangle, remove the inner square.
    half = [reflect(C), reflect(along(B, D, Q(1, 2))), reflect(B)]
    inside = half
    square = rect(-HALF, HALF, -HALF, HALF)
    require(all(K.side(a, b, p) > 0 for a, b in cycle(half) for p in square),
            'mask frame does not fit')
    for a, b in cycle(square):
        yield clip(inside, b, a)
        inside = clip(inside, a, b)
    require(set(inside) == set(square), 'wrong frame boundary')


def mask(rows):
    rows = list(rows)
    require(rows and rows[0] and all(len(r) == len(rows[0]) and set(r) <= set('#.')
                                    for r in rows), 'expected rows of # and . of equal width')
    # Preserve the aspect ratio by surrounding the shorter dimension with blanks.
    n = max(len(rows), len(rows[0]))
    left = (n-len(rows[0])) // 2
    top = (n-len(rows)) // 2
    blanks = '.'*n
    grid = [blanks]*top + [('.'*left + r).ljust(n, '.') for r in rows]
    grid += [blanks]*(n-len(grid))
    def at(i):
        return HALF * (Q(2*i, n)-1)
    for i, row in enumerate(grid):
        x = 0
        for token, run in groupby(row):
            end = x + len(list(run))
            yield token == '#', rect(at(x), at(end), -at(i+1), -at(i))
            x = end


def diamonds(coords):
    n = len(coords)
    R = Q(1, 8192 * (n+1))
    step = R / (4*(n+1))
    left = -HALF
    for j, x in enumerate(coords):
        require(0 <= x <= 1, 'coordinates must be in [0,1]')
        z = 20*j*R
        s = (3*j+1+x)*step
        lo, hi = z-s, z+s
        require(left < lo < hi < HALF and s < HALF, 'overlapping marks')
        yield False, rect(left, lo, -HALF, HALF)
        yield False, rect(lo, hi, -HALF, -s)
        yield False, rect(lo, hi, s, HALF)
        tips = [local(z, -s), local(hi, 0), local(z, s), local(lo, 0)]
        yield True, tips
        for i, p in enumerate(rect(lo, hi, -s, s)):
            yield False, [p, tips[i], tips[i-1]]
        left = hi
    yield False, rect(left, HALF, -HALF, HALF)


def tris(poly):
    for j in range(1, len(poly)-1):
        a, b, c = poly[0], poly[j], poly[j+1]
        orient = K.side(a, b, c)
        if orient:
            yield (a, b, c) if orient > 0 else (a, c, b)


def build(pieces, info):
    original = base()
    old = [tuple(map(tuple, t)) for t in original['prototype']]
    require(old[7:9] == [(B, E, F), (B, A, E)], 'wrong starting triangle order')
    fixed = old[:7] + [(B, A, D), (C, D, E), (C, E, F)] + old[9:]
    shapes = [(False, poly) for poly in frame()] + list(pieces)
    added, removed, kept = [], [], []
    for ink, poly in shapes:
        for region in [poly, list(map(twin, poly))]:
            if ink:
                added.extend(tris(region))
                removed.extend(tris(list(map(reflect, region))))
            else:
                kept.extend(tris(list(map(reflect, region))))
    for i, j in enumerate(PARTNER):
        def vertices(items, k):
            return {K.move(original['moves'][k], p) for t in items for p in t}
        require(vertices(added, i) == vertices(removed, j), 'wrong window exchange')
    triangles = fixed + kept + added
    f = lcm(*(Q(x).denominator for t in triangles for p in t for x in p))
    mesh = [tuple(tuple(int(x*f) for x in p) for p in t) for t in triangles]
    groups = sorted(components(K, mesh), key=min)
    original['den'] *= f
    original['vertices'] = [scale(f, p) for p in original['vertices']]
    for move in original['moves']:
        move['offset'] = scale(f, move['offset'])
    original['prototype'] = [mesh[i] for group in groups for i in sorted(group)]
    original['groups'] = list(map(len, groups))
    original['family'] = info
    cells = [K.transport(move, t) for move in original['moves'] for t in mesh]
    edges = [e for t in cells for e in cycle(t)] + [(q, p) for p, q in cycle(original['vertices'])]
    original['joins'] = K.split(edges)
    return original


def marks(coords):
    values = list(map(Q, coords))
    return build(diamonds(values), {'mode': 'marks', 'coordinates': list(map(str, values))})


def picture(rows):
    return build(mask(rows), {'mode': 'mask', 'rows': rows})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    src = parser.add_mutually_exclusive_group(required=True)
    src.add_argument('--mask', type=Path, help='grid of # and .')
    src.add_argument('--marks', nargs='*', type=Q, help='normalized coordinates in [0,1]')
    parser.add_argument('-o', '--out', type=Path, help='write a new JSON file')
    args = parser.parse_args()
    if args.out and args.out.exists():
        parser.error('output file already exists')
    try:
        data = picture(args.mask.read_text().splitlines()) if args.mask else marks(args.marks)
        print(verify(data))
    except (ValueError, ZeroDivisionError) as e:
        parser.error(str(e))
    if args.out:
        args.out.write_text(json.dumps(data, separators=(',', ':')) + '\n')


if __name__ == '__main__':
    main()
