"""Assemble the offline viewer. Geometry and mesh are read from the same integer data."""
from pathlib import Path
import sys
from family import A,B,C,D,E,F as cornerF,PARTNER
from plates import ROOT, PALETTES, Field, outlines, path, plane, json, svg


def build():
    records = {}
    for src in sorted((ROOT/'certificates').glob('*.json')):
        data = json.loads(src.read_text())
        F = Field(data['d'])
        triangles = [[plane(data, F.move(m, p), True) for p in t]
                     for m in data['moves'] for t in data['prototype']]
        records[data['n']] = dict(cert=data, file=src.name, colors=PALETTES[data['n']],
                                  rings=outlines(data), mesh=path(triangles))
        if data['n']==12:
            records[12]['family'] = dict(vertices=[A,B,C,D,E,cornerF],partner=PARTNER)
        yield ROOT/'figures'/(src.stem+'.svg'), svg(data)
    template = Path(__file__).with_name('viewer.template').read_text()
    for ext in ['css', 'js', 'template']:
        extra = Path(__file__).with_name('family.'+ext).read_text()
        template = template.replace('__FAMILY_' + ext.upper() + '__', extra)
    content = template.replace('__CERTIFICATES__', json.dumps(records, separators=(',', ':')))
    yield ROOT/'demo.html', content


if __name__ == '__main__':
    for dst, data in build():
        if '--check' in sys.argv:
            if dst.read_text() != data:
                raise SystemExit(f'Out of date: {dst.name}')
        else:
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_text(data)
        print(dst.name)
