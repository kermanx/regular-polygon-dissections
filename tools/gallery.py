"""Build the README diagram and optional animation from the three path-connected certificates.

Run with --media for PNG and WebP. That option uses Playwright with Chrome
and the img2webp executable. The SVG uses the Python standard library only.
"""
import argparse
from base64 import b64decode
from math import cos, hypot, pi, sin
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from path_viewer import record, ROOT
from route import read, graph, route
from plates import plane

TITLES = ['Pentagon', 'Decagon', 'Dodecagon']
PICKS = {5: (148, 154), 10: (184, 268), 12: (25, 72)}
INK = '#152f39'
PAPER = '#fffefb'
MUTED = '#dfe9e6'


def scenes():
    for name, n in zip(TITLES, PICKS):
        d = read(n)
        v = record(d)
        route_data = route(d, graph(d), *PICKS[n])
        track = [plane(route_data, p) for p in route_data['points']]
        assert route_data['segments'] == v['limit']
        k = d['k']
        # First rotate and translate, then reflect the entire moving part.
        rot = {5: 4*pi/5, 10: -pi/5, 12: pi/6}[n]
        axis = pi/12 if n == 12 else 0.
        u = complex(cos(rot), sin(rot))
        w = complex(cos(2*axis), sin(2*axis))
        z = complex(*v['copies'][1][0])-u*complex(*v['copies'][0][0])
        for i, point in enumerate(v['copies'][0]):
            p = complex(*point)
            q = u*p+z
            for m, x in [(0, p), (1, q), (k//2+1, w*q.conjugate()), (k//2, w*p.conjugate())]:
                assert abs(x-complex(*v['copies'][m][i])) < 2.e-12
        yield dict(n=n, k=k, name=name, angle=rot, axis=axis, offset=(z.real, z.imag),
                   mesh=v['mesh'], points=v['copies'], hull=v['outline'], colors=v['colors'],
                   track=track, count=v['limit'], shift=(1+cos(4*pi/5))/2 if n == 5 else 0)


def path(row, collection):
    return ''.join('M'+' '.join(f'{row[i][0]:.8f},{-row[i][1]:.8f}'
                                for i in tri)+'Z' for tri in collection)


def svg(cases):
    width, height = 1500, 1270
    chunks = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{2*width}" height="{2*height}" '
        f'viewBox="0 0 {width} {height}" role="img" aria-labelledby="t d">',
        '<title id="t">Three congruent dissections</title>',
        '<desc id="d">Read each column from the full tiling to the four placements '
        'and a path within a single part. Every highlighted triangle moves together.</desc>',
        f'<rect width="{width}" height="{height}" fill="{PAPER}"/>'
    ]
    def text(x, y, s, size, color=INK, serif=False):
        family = 'Georgia,serif' if serif else 'Arial,sans-serif'
        chunks.append(f'<text x="{x}" y="{y}" font-family="{family}" text-anchor="middle" '
                      f'font-size="{size}" fill="{color}">{s}</text>')
    def line(a, b, c, d, color='#cbd8d3', width=1):
        chunks.append(f'<path d="M{a} {b} L{c} {d}" fill="none" stroke="{color}" stroke-width="{width}"/>')
    def board(v, x, y, scale, part=None, trail=False):
        chunks.append(f'<g transform="translate({x-v["shift"]*scale:.5f} {y}) scale({scale})">'
                      f'<path fill="{MUTED}" d="{path(v["hull"],[range(v["n"])])}"/>')
        for i, cc in enumerate(v['colors']):
            if part is not None and part != i:
                continue
            shape = path(v['points'][i], v['mesh'])
            chunks.append(f'<path fill="{cc}" d="{shape}"/>')
        chunks.append(f'<path fill="none" stroke="#30505b" stroke-width="{0.9/scale}" '
                      f'd="{path(v["hull"],[range(v["n"])])}"/>')
        if trail:
            route_path = 'M'+' '.join(f'{a:.8f},{-b:.8f}' for a,b in v['track'])
            for w, color in [(4.7, INK), (2.5, '#ffca3e')]:
                chunks.append(f'<path d="{route_path}" stroke="{color}" stroke-width="{w/scale}" '
                              'stroke-linejoin="round" stroke-linecap="round" fill="none"/>')
            for a,b in (v['track'][0], v['track'][-1]):
                chunks.append(f'<circle cx="{a}" cy="{-b}" r="{6/scale}" fill="#ffca3e" '
                              f'stroke="{INK}" stroke-width="{1.8/scale}"/>')
        chunks.append('</g>')
    for i,v in enumerate(cases):
        x=250+500*i
        n,k=v['n'],v['k']
        s=1.048 if n==5 else 1
        if i:
            line(x-250,36,x-250,1236)
        text(x,60,v['name'],36,serif=True)
        text(x,99,str(k)+' congruent parts',23,'#12666c')
        board(v,x,262,142*s)
        line(x-205,433,x+205,433)
        text(x,475,'Four placements of one part',24,serif=True)
        for j, label in enumerate(['X', 'R(X)', 'F(X)', 'F(R(X))']):
            xx=x+(-111 if j%2==0 else 111)
            yy=579+(j//2)*208
            board(v,xx,yy,81*s, (j%2)+(j//2)*(k//2))
            text(xx,yy+104,label,18,serif=True)
        for yy in (579,787):
            line(x-15,yy,x+15,yy,INK,1.6)
            line(x+7,yy-5,x+15,yy,INK,1.6)
            line(x+7,yy+5,x+15,yy,INK,1.6)
        line(x-205,923,x+205,923)
        board(v,x,1074,125*s,0,True)
        text(x,1233,f'A path in {v["count"]} segments',22)
    return '\n'.join(chunks+['</svg>'])+'\n'


def media(cases):
    from playwright.sync_api import sync_playwright
    with sync_playwright() as pw, TemporaryDirectory() as pathdir:
        browser = pw.chromium.launch(channel='chrome',headless=True)
        page = browser.new_page()
        page.evaluate(Path(__file__).with_name('gallery.js').read_text(), cases)
        def render(a,b,full,width=1080):
            raw=page.evaluate('(args)=>window.frame(...args)', [a,b,full,width])
            return b64decode(raw)
        (ROOT/'dissections.png').write_bytes(render(0,0,1,3240))
        # Each move sweeps the same prototype, with a pause at the exact image.
        stops=[(0,0,1,1500),(0,0,0,700),(1,0,0,750),(1,1,0,750),
               (0,1,0,750),(0,0,0,650),(0,0,1,500)]
        frames=[]
        for i, (a,b,c,d) in enumerate(stops):
            if i:
                aa,bb,cc,_=stops[i-1]
                steps=13 if c!=cc else 38
                for j in range(1,steps):
                    w=(1-cos(pi*j/steps))/2
                    frames.append((42,render(aa+(a-aa)*w,bb+(b-bb)*w,cc+(c-cc)*w)))
            frames.append((d,render(a,b,c)))
        browser.close()
        assert frames[0][1]==frames[-1][1]
        command=['img2webp','-loop','0','-lossless','-q','75','-m','3']
        for j,(duration,data) in enumerate(frames):
            p=Path(pathdir)/('%04d.png'%j)
            p.write_bytes(data)
            command.extend(['-d', str(duration),str(p)])
        subprocess.run(command+['-o',str(ROOT/'dissections.webp')],check=True)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--check',action='store_true')
    p.add_argument('--media',action='store_true')
    opts=p.parse_args()
    data=list(scenes())
    target=ROOT/'dissections.svg'
    diagram=svg(data)
    if opts.check:
        if target.read_text()!=diagram:
            raise SystemExit('Stale diagram')
    else:
        target.write_text(diagram)
    print(target.name)
    if opts.media:
        media(data)
