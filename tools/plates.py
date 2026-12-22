"""Construct display polygons from the certified triangulations. No external packages."""
from collections import Counter
from itertools import accumulate
from math import sqrt
import json
from exact import cycle, Field
from generate import ROOT

PALETTES = {
    10: ['#166C80','#F19B52','#905990','#79B6A1','#E25949','#7298C8','#EFC252','#293F60'],
    12: ['#156D81','#F49A54','#A65F91','#86BCAE','#E56454','#7FA6D0','#E8C356','#344F75',
         '#B6425C','#68B3BC','#E8A5A3','#345854','#DB762D','#60589B','#A2B65B','#8D4851']
}


def outlines(data):
    # Only cancel identical, oppositely oriented *internal* sides.
    ts = [tuple(map(tuple, t)) for t in data['prototype']]
    starts = [0] + list(accumulate(data['groups']))
    rings = []
    for lo, hi in zip(starts, starts[1:]):
        es = Counter(e for t in ts[lo:hi] for e in cycle(t))
        boundary = es - Counter((v, u) for (u, v) in es.elements())
        nxt = dict(boundary.elements())
        if sum(boundary.values()) != len(nxt):
            raise ValueError('branched polygon')
        ring = []
        p = min(nxt)
        while p in nxt:
            ring.append(p)
            p = nxt.pop(p)
        if p != ring[0] or nxt:
            raise ValueError('not a single simple boundary')
        rings.append(ring)
    return rings


def plane(data, p, out=False):
    a, b, c, d = p
    w = sqrt(data['d'])
    s = sqrt((data['h'][0] + data['h'][1]*w) / data['g'])
    den = data['den'] * (data['m'] if out else 1)
    return ((a + b*w)/den, (c + d*w)*s/den)


def drawing(data):
    F = Field(data['d'])
    rings = outlines(data)
    def draw(m):
        return [[plane(data, F.move(m, p), True) for p in ring] for ring in rings]
    return [draw(m) for m in data['moves']]


def path(polygons):
    return ' '.join('M ' + ' L '.join(f'{x:.11f},{-y:.11f}' for x, y in p) + ' Z'
                    for p in polygons)


def svg(data):
    n, k = data['n'], data['k']
    content = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="-1.04 -1.04 2.08 2.08" '
        'width="1080" height="1080" role="img">',
        f'<title>Regular {n}-gon in {k} congruent parts</title>',
        '<g stroke="#fffdf8" stroke-width="0.002" stroke-linejoin="round">'
    ]
    for i, shape in enumerate(drawing(data)):
        content.append(f'<path id="part-{i}" fill="{PALETTES[n][i]}" d="{path(shape)}"/>')
    content.extend(['</g>', '</svg>'])
    return '\n'.join(content) + '\n'


def main():
    (ROOT/'figures').mkdir(exist_ok=True)
    for src in sorted((ROOT/'certificates').glob('*.json')):
        data = json.loads(src.read_text())
        (ROOT/'figures'/(src.stem+'.svg')).write_text(svg(data))
        print(src.stem, list(map(len, outlines(data))))


if __name__ == '__main__':
    main()
