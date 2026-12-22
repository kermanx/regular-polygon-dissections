"""Offline exhibits of the path-connected tilings. Requires only the standard library."""
import json
import sys
from pathlib import Path

from connected import CASES, layers
from verify import plausible_pairs, contact
from plates import Field, path, plane, PALETTES, ROOT

COLORS = dict(PALETTES)
COLORS[5] = ['#116D76', '#EE994C', '#934E76', '#8FBCAC']


def record(d):
    """Use integer point labels for adjacency and floating point only for drawing."""
    F = Field(d['d'])
    ts = [tuple(map(tuple, t)) for t in d['prototype']]
    index = {p: i for i, p in enumerate(dict.fromkeys(p for t in ts for p in t))}
    faces = [[index[p] for p in t] for t in ts]
    group = [i for i, count in enumerate(d['groups']) for _ in range(count)]
    touch = sorted({tuple(sorted((group[i], group[j])))
                    for i, j in plausible_pairs(F, ts, touching=True)
                    if group[i] != group[j] and contact(F, ts[i], ts[j])})
    copies = [[plane(d, F.move(m, p), True) for p in index] for m in d['moves']]
    return dict(mesh=faces, limit=layers(d)[2], copies=copies, touch=touch, colors=COLORS[d['n']], cert=d,
                outline=[plane(d, p, True) for p in d['vertices']])


def svg(data):
    m = data['mesh']
    texts = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="-1.025 -1.025 2.05 2.05" '
        'width="1440" height="1440" role="img">',
        f'<title>Regular {data["cert"]["n"]}-gon in {len(data["colors"])} path-connected congruent parts</title>',
    ]
    for i, (points, color) in enumerate(zip(data['copies'], data['colors'])):
        curve = path([[points[p] for p in t] for t in m])
        texts.append(f'<path id="part-{i}" fill="{color}" d="{curve}"/>')
    texts += [f'<path stroke="#183539" stroke-width=".0022" fill="none" d="{path([data["outline"]])}"/>', '</svg>']
    return '\n'.join(texts) + '\n'


def build():
    cases = {}
    for n, name in CASES.items():
        d = json.loads((ROOT/'connected'/f'{name}.json').read_text())
        cases[n] = record(d)
        yield ROOT/'figures'/f'{name}.svg', svg(cases[n])
    template = Path(__file__).with_name('paths.template').read_text()
    js = Path(__file__).with_name('paths.js').read_text()
    yield ROOT/'connected.html', template.replace('__PLAYER__', js).replace(
        '__CASES__', json.dumps(cases, separators=(',', ':')))


if __name__ == '__main__':
    for file, source in build():
        if '--check' in sys.argv:
            if file.read_text() != source:
                raise SystemExit('Stale output ' + file.name)
        else:
            file.write_text(source)
        print(file.name)
