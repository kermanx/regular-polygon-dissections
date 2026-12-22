#!/usr/bin/env python3
"""Optional comparison with dtq1997's original prototype.txt, supplied separately.

The published coordinate convention is ((a+b*t) + (c+d*t)*z)/8,
where z = exp(2*pi*i/5) and t = (sqrt(5)-1)/2. Convert to our
denominator-32 chart (x, y/sin(pi/5)) by expanding these products.
This is a check of that specific data file, independent of our Lean proof.
"""
import argparse
from hashlib import sha256
from itertools import combinations
from pathlib import Path

from exact import Field, cycle
from verify import components, contact, outside, require

SHA256 = 'a9b7c71e9061de687322590558eaf7d9e2cffd1e996ed5fb15db1e1328a277b8'


def convert(a, b, c, d):
    return (4*a-2*b-c+3*d, 2*b+c-d, 2*c+4*d, 2*c)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('file', type=Path)
    source = parser.parse_args().file.read_bytes().replace(b'\r\n', b'\n')
    require(sha256(source).hexdigest() == SHA256, 'expected prototype.txt at dtq1997/pentagon-in-four 9b80273')
    cells, F = [], Field(5)
    for line in source.splitlines():
        if not line.strip():
            continue
        row = list(map(int, line.split()))
        require(len(row) >= 12 and len(row) % 4 == 0, 'bad polygon data')
        poly = [convert(*row[i:i+4]) for i in range(0, len(row), 4)]
        require(len(set(poly)) == len(poly), 'repeated vertex')
        if F.side(*poly[:3]) < 0:
            poly.reverse()
        for a, b in cycle(poly):
            require(all(F.side(a,b,p) > 0 for p in poly if p != a and p != b),
                    'expected a strictly convex atom')
        cells.append(poly)
    for a,b in combinations(cells,2):
        require(outside(F,a,b) or outside(F,b,a), 'atom interiors overlap')
    closed, opened = components(F,cells,contact), components(F,cells)
    print(f'Original data at 9b80273, SHA-256 {SHA256}')
    print(f'{len(cells)} convex atoms, {len(closed)} closed components, {len(opened)} interior components.')


if __name__ == '__main__':
    main()
