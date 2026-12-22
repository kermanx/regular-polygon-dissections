"""Assemble the offline viewer. Geometry and mesh are read from the same integer data."""
from pathlib import Path
import sys
from path_viewer import build as build_paths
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
    # Bundle both exhibits in one file. Only a fixed list of fragment IDs is admitted.
    main = next(source for dst, source in build_paths() if dst.name == 'connected.html')
    router = Path(__file__).with_name('exhibit.js').read_text()
    inner = content.replace('<body>', '<body data-exhibit="__FRAGMENT__">')
    router = router.replace('__EXHIBIT__', json.dumps(inner).replace('<', r'\u003c'))
    main = main.replace('<body>', '<body data-prefix="path" data-repo="'
                        'https://github.com/kermanx/regular-polygon-dissections/blob/main/">')
    main = main.replace('href="demo.html#families"', 'href="#families"')
    yield ROOT/'demo.html', main.replace('<script type="application/json" id="cases">',
                                         '<script>\n' + router + '</script>\n'
                                         '<script type="application/json" id="cases">')


if __name__ == '__main__':
    for dst, data in build():
        if '--check' in sys.argv:
            if dst.read_text() != data:
                raise SystemExit(f'Out of date: {dst.name}')
        else:
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_text(data)
        print(dst.name)
