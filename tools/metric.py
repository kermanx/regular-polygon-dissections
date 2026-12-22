#!/usr/bin/env python3
"""Turn a finite rational distance matrix into dodecagon certificates.

Input is a square CSV matrix without headers. Fractions and decimals are
accepted. By default the fixed-frame layered cube uses L=(2-sqrt(3))/sqrt(6)
as its unit. Pass --align for the optimal-alignment statement, with distances
reported in circumradius units. See dodecagon_finite_metric, dodecagon_shape_metric.
The independent planar verifier runs on each prototype.
"""
from argparse import ArgumentParser
import csv
from fractions import Fraction
import json
from pathlib import Path
from math import lcm
from family import construct
from pattern import marks
from verify import require, verify


def distances(matrix):
    rows = [[Fraction(x) for x in row] for row in matrix]
    n = len(rows)
    require(all(len(row) == n for row in rows), 'expected a square distance matrix')
    for i, row in enumerate(rows):
        for j, value in enumerate(row):
            where = f'at row {i+1}, column {j+1}'
            require(value == 0 if i == j else value > 0, 'invalid distance ' + where)
            require(value == rows[j][i], 'matrix is not symmetric ' + where)
            require(all(value <= row[k] + rows[k][j] for k in range(n)),
                    'triangle inequality fails ' + where)
    return rows


def realize(matrix, show=print, *, align=False):
    rows = distances(matrix)
    n = len(rows)
    diameter = max((max(row) for row in rows), default=Fraction(0))
    bound = max(diameter, Fraction(1))
    unit = 'circumradius' if align else 'L'
    factor = 1 / ((32768*(n+1)**2 if align else 8*max(n, 1)) * bound)
    show(f'{n} points. All distances are multiplied by ({factor}) * {unit}.')
    points = [[x / bound for x in row] for row in rows]
    certificates = []
    for i, p in enumerate(points):
        record = marks(p) if align else construct(p, 'cube')
        show(f'Point {i+1}. ' + verify(record))
        certificates.append(record)
    if align:
        # The first diamond of each equal pair is axis aligned in the window.
        # Its horizontal span measures twice the radius. Read this from the mesh.
        from itertools import accumulate
        sizes = []
        for p, rec in zip(points, certificates):
            starts = [0] + list(accumulate(rec['groups']))
            row = []
            for j in range(n):
                t = 10 + 2*j
                parts = rec['prototype'][starts[t]:starts[t+1]]
                pts = {tuple(v) for tri in parts for v in tri}
                require(len(pts) == 4 and len({v[1] for v in pts}) == 1,
                        'expected an axis-aligned mark')
                span = max(v[0] for v in pts) - min(v[0] for v in pts)
                row.append(Fraction(span, 2*rec['den']))
            require([32768*(n+1)**2*x-3*j-1 for j, x in enumerate(row)] == p,
                    'coordinates not recovered from the diamonds')
            sizes.append(row)
    else:
        # The disjoint size intervals put layers in reverse coordinate order.
        sizes = [list(map(Fraction, rec['family']['scales']))[::-1] for rec in certificates]
        for p, lengths in zip(points, sizes):
            require([8*n*x - 4*(n-j-1) - 1 for j, x in enumerate(lengths)] == p,
                    'coordinates not recovered from the diameter list')
    scaled = []
    for i, p in enumerate(sizes):
        line = [max(abs(x-y) for x, y in zip(p, q)) for q in sizes]
        require(line == [factor*x for x in rows[i]], 'distance-coordinate check failed')
        scaled.append(line)
    label = 'Minimum over all Euclidean motions' if align else 'Fixed frame'
    show(f'{label}. Exact Hausdorff distances in units of {unit}')
    for line in scaled:
        show(', '.join(map(str, line)))
    return {'alignment': 'optimal' if align else 'fixed',
            'distance_factor_in_' + unit: str(factor),
            'hausdorff_in_' + unit: [list(map(str, row)) for row in scaled],
            'certificates': certificates}


def proof(matrix):
    """Produce Lean code from rational inputs, without importing generated geometry."""
    rows = distances(matrix)
    n = len(rows)
    den = lcm(*(x.denominator for row in rows for x in row))
    weights = [[int(x * den) for x in row] for row in rows]
    bound = max([den] + [max(row) for row in weights])
    factor = Fraction(den, 32768 * (n+1)**2 * bound)
    def lean_vector(items):
        return '![' + ', '.join(map(str, items)) + ']'
    literal = '![' + ',\n    '.join(lean_vector(row) for row in weights) + ']'
    if not n:
        literal = 'fun i => Fin.elim0 i'
    src = Path(__file__).with_name('metric.lean.in').read_text()
    data = dict(N=n, DEN=den, MATRIX=literal, NUM=factor.numerator,
                DIV=factor.denominator, BOUND=bound)
    for key, value in data.items():
        src = src.replace('@' + key + '@', str(value))
    return src


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('csv', type=Path)
    parser.add_argument('--align', action='store_true', help='minimize over all Euclidean motions')
    parser.add_argument('-o', '--out', type=Path, help='write a new JSON file')
    parser.add_argument('--lean', type=Path, help='write an optimal-alignment Lean proof with --align')
    parser.add_argument('--check-lean', type=Path, help='compare an existing proof with --align')
    args = parser.parse_args()
    if (args.lean or args.check_lean) and not args.align:
        parser.error('a Lean table proof requires --align')
    if args.lean and (args.lean.exists() or args.lean == args.out or args.lean.suffix != '.lean'):
        parser.error('choose a new .lean file distinct from the JSON file')
    if args.out and args.out.exists():
        parser.error('output file already exists')
    try:
        with args.csv.open(encoding='utf-8-sig', newline='') as stream:
            rows = [row for row in csv.reader(stream) if row]
        result = realize(rows, align=args.align)
        if args.check_lean:
            require(proof(rows) == args.check_lean.read_text(), 'Lean input or template mismatch')
        if args.lean:
            with args.lean.open('x') as stream:
                stream.write(proof(rows))
    except (ValueError, ZeroDivisionError) as e:
        parser.error(str(e))
    if args.out:
        with args.out.open('x') as stream:
            json.dump(result, stream, separators=(',', ':'))
            stream.write('\n')
