#!/usr/bin/env python3
"""Construct exact sample members of the dodecagon families with the standard library.

For cap and bands, use rational *scales*: diameters in units of L=(2-sqrt(3))/sqrt(6).
For cube, give n normalized coordinates in [0,1] in order from outermost to innermost.
The actual displacement of coordinate j is the supplied number times L/(8n).
The Lean theorems allow arbitrary real parameters. These samples do not approximate
an irrational parameter by a rational one in the proof.
"""
from fractions import Fraction
from functools import reduce
from math import gcd
from pathlib import Path
import argparse
import json

from exact import Field, cycle
from generate import ROOT
from verify import verify, scale, require

# Names and original grid units agree with Dissections/Refinement.lean.
A = (0, -12, 12, 0)
B = (-12, -4, 0, 8)
C = (-6, -6, -18, 18)
D = (6, -14, -6, 10)
E = (6, -12, 0, 6)
F = (-9, -3, -3, 9)
PARTNER = [12, 5, 10, 7, 8, 1, 14, 3, 4, 13, 2, 15, 0, 9, 6, 11]


def base():
    return json.loads((ROOT/'certificates'/'Dodecagon.json').read_text())


def along(p, q, r):
    return tuple((1-r)*x + r*y for x, y in zip(p, q))


def cap(t):
    return C, along(C, B, t), along(C, D, t)


def strip(lo, hi):
    _, b, d = cap(hi)
    _, p, q = cap(lo)
    return [(p, b, d), (d, q, p)]


def reflected(data, f, tri):
    def image(p):
        return scale(Fraction(1, 2), f.move(data['moves'][12], p))
    a, b, c = tri
    return image(a), image(c), image(b)


def construct(values, mode):
    data = base()
    f = Field(3)
    require(mode in ['cap', 'bands', 'cube'], 'unknown construction')
    inputs = list(map(Fraction, values))
    family = {'mode': mode}
    if mode == 'cube':
        require(all(0 <= x <= 1 for x in inputs), 'cube coordinates must be in [0,1]')
        family['coordinates'] = list(map(str, inputs))
        values = [(4*j + 1 + x) / (8*len(inputs)) for j, x in enumerate(reversed(inputs))]
    else:
        values = sorted(set(inputs))
    family['scales'] = list(map(str, values))
    if not values and mode != 'cap':
        data['family'] = family
        return data
    require(values and 0 < values[0] and values[-1] <= Fraction(1, 2), 'scale out of range')
    require(mode != 'cap' or len(values) == 1, 'give one scale for a cap')
    require(mode != 'bands' or values[-1] < Fraction(1, 2), 'bands require scales < 1/2')
    old = [tuple(map(tuple, t)) for t in data['prototype']]
    require(old[7:9] == [(B, E, F), (B, A, E)], 'wrong input block')
    keep = [(B, A, D), (C, D, E), (C, E, F)]
    moved = []
    if mode == 'cap':
        x, = values
        keep.extend(strip(x, Fraction(1)))
        moved = [[cap(x)]]
    else:
        # The innermost component is a triangle. Outer components are bands.
        prev = values[0]
        moved.append([cap(prev)])
        for j, x in enumerate(values[1:], 1):
            mid = Fraction(j, 2*len(values)) if mode == 'cube' else (prev+x)/2
            keep.extend(strip(prev, mid))
            moved.append(strip(mid, x))
            prev = x
        keep.extend(strip(prev, Fraction(1)))
    chips = [[reflected(data, f, tri) for tri in band] for band in moved]
    # Check every exchanged triangle or quadrilateral on its actual vertices.
    for band, new in zip(moved, chips):
        for i, j in enumerate(PARTNER):
            def points(tiles, idx):
                return {f.move(data['moves'][idx], p) for t in tiles for p in t}
            require(points(new, i) == points(band, j), 'exchange permutation failed')
    triangles = old[:7] + keep + old[9:] + sum(chips, [])
    data['groups'][3] = len(keep)
    data['groups'] += list(map(len, chips))
    def lcm(x, y):
        return x // gcd(x, y) * y
    k = reduce(lcm, (v.denominator for t in triangles for p in t for v in p), 1)
    data['den'] *= k
    data['vertices'] = [scale(k, p) for p in data['vertices']]
    for m in data['moves']:
        m['offset'] = scale(k, m['offset'])
    data['prototype'] = [[tuple(int(v*k) for v in p) for p in tri] for tri in triangles]
    data['family'] = family
    cells = [f.transport(m, t) for m in data['moves'] for t in data['prototype']]
    edges = [e for t in cells for e in cycle(t)] + [(q, p) for p, q in cycle(data['vertices'])]
    data['joins'] = f.split(edges)
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=['cap', 'bands', 'cube'])
    parser.add_argument('values', nargs='*', type=Fraction)
    parser.add_argument('-o', '--out', type=Path)
    args = parser.parse_args()
    data = construct(args.values, args.mode)
    print(verify(data))
    if args.out:
        args.out.write_text(json.dumps(data, separators=(',', ':')) + '\n')


if __name__ == '__main__':
    main()
