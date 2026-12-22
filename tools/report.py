"""Draw the illustrated note from the released certificates.

Optional dependencies: matplotlib (embedded fonts and formulas), reportlab
and, for --posters only, PyMuPDF. This script does not run during proof replay.
"""
from calendar import timegm
from functools import lru_cache
import csv
from fractions import Fraction as Q
from math import sqrt, dist
from pathlib import Path
import json
import os
import sys

import matplotlib
from matplotlib.font_manager import FontProperties
from matplotlib.mathtext import MathTextParser
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas

import family
import islands
import pattern
import route
from gallery import scenes, PICKS
from plates import ROOT, PALETTES, plane, drawing, Field

REPO = 'https://github.com/kermanx/regular-polygon-dissections'
ORIGIN = 'https://github.com/dtq1997/pentagon-in-four'
SHA = '9b802736f190112bbcd80068f9c21c062c77fad6'
PAPER, INK, SUB = '#FFFEFA', '#152F39', '#435F66'
TEAL, RED, YELLOW, BLUE = '#006D67', '#AD4B2E', '#FFCC43', '#156D81'
LINE, SOFT, SILVER = '#C6D7D3', '#EDF4F0', '#E2EAE7'
W, H, M = 612, 828, 46
R, X, TW = W - M, W / 2, W - 2 * M
N = 7
L = (2 - sqrt(3)) / sqrt(6)
TREES = {v['n']: v for v in scenes()}
SMALL = {n: json.loads((ROOT / 'certificates' / (TREES[n]['name'] + '.json')).read_text())
         for n in (10, 12)}
FONTS = Path(matplotlib.get_data_path()) / 'fonts' / 'ttf'
for name, face in [('Roman', 'STIXGeneral'), ('Italic', 'STIXGeneralItalic'),
                   ('Bold', 'STIXGeneralBol'), ('Sans', 'DejaVuSans'),
                   ('Label', 'DejaVuSans-Bold'), ('Mono', 'DejaVuSansMono')]:
    pdfmetrics.registerFont(TTFont(name, str(FONTS / (face + '.ttf'))))
math_parser = MathTextParser('path')
math_fonts = {}


def text(x, y, s, size=11, font='Sans', color=INK, align='left', tracking=0):
    s = str(s)
    width = pdfmetrics.stringWidth(s, font, size) + max(len(s)-1, 0) * tracking
    x -= {'left': 0, 'center': width/2, 'right': width}[align]
    assert 0 <= x <= x+width <= W and 0 <= y <= H, (s, x, y, width)
    c.setFillColor(HexColor(color))
    if tracking:
        obj = c.beginText(x, H-y)
        obj.setFont(font, size)
        obj.setCharSpace(tracking)
        obj.textOut(s)
        obj.setCharSpace(0)
        c.drawText(obj)
    else:
        c.setFont(font, size)
        c.drawString(x, H-y, s)
    return width


def line(x, y, u, v, color=LINE, width=0.65, dash=None):
    c.saveState()
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(width)
    if dash:
        c.setDash(dash)
    c.line(x, H-y, u, H-v)
    c.restoreState()


def paint(bg, border, w):
    if bg:
        c.setFillColor(HexColor(bg))
    if border:
        c.setStrokeColor(HexColor(border))
        c.setLineWidth(w)
    return dict(fill=int(bool(bg)), stroke=int(bool(border)))


def rect(x, y, w, h, bg, border=None, weight=0.6):
    c.rect(x, H-y-h, w, h, **paint(bg, border, weight))


def dot(x, y, r, bg, border=None, weight=0.7):
    c.circle(x, H-y, r, **paint(bg, border, weight))


def mesh(polys, bg, border=None, w=0.4):
    path = c.beginPath()
    for ring in polys:
        path.moveTo(ring[0][0], H-ring[0][1])
        for x, y in ring[1:]:
            path.lineTo(x, H-y)
        path.close()
    c.drawPath(path, fillMode=1, **paint(bg, border, w))


def poly(points, bg, border=None, w=0.4):
    mesh([points], bg, border, w)


def track(points, size, letters=False):
    p = c.beginPath()
    p.moveTo(points[0][0], H-points[0][1])
    for x, y in points[1:]:
        p.lineTo(x, H-y)
    for color, w in [(INK, 2.9 * size), (YELLOW, 1.55 * size)]:
        c.drawPath(p, **paint(None, color, w))
    for (x, y), label in zip([points[0], points[-1]], 'AB'):
        dot(x, y, (6 if letters else 2.9)*size, YELLOW, INK, size * 0.8)
        if letters:
            text(x, y+2.3*size, label, 6.8*size, 'Label', INK, 'center')


@lru_cache(None)
def typeset(expr, size):
    run = math_parser.parse('$'+expr+'$', dpi=72, prop=FontProperties(size=size, math_fontfamily='stix'))
    for font, *_ in run.glyphs:
        if font.fname not in math_fonts:
            key = 'Math' + str(len(math_fonts))
            math_fonts[font.fname] = key
            pdfmetrics.registerFont(TTFont(key, font.fname))
    return run


def eq(x, y, expr, size=15, color=INK, align='center'):
    result = typeset(expr, size)
    x -= {'left': 0, 'center': result.width/2, 'right': result.width}[align]
    for font, scale, number, *_, u, v in result.glyphs:
        text(x+u, y-v, chr(number), scale, math_fonts[font.fname], color)
    for u, v, w, h, *_ in result.rects:
        rect(x+u, y-v-h, w, h, color)


def paragraph(x, y, width, s, size=12.8, step=16.5, color=INK, font='Roman', limit=None):
    row = ''
    for word in s.split():
        candidate = (row+' '+word).strip()
        if pdfmetrics.stringWidth(candidate, font, size) > width:
            text(x, y, row, size, font, color)
            y += step
            row = word
        else:
            row = candidate
    text(x, y, row, size, font, color)
    if limit:
        assert y <= limit, (s[:50], y, limit)
    return y


def link(x, y, label, url, size=8.3, font='Mono', color=TEAL):
    z = text(x, y, label, size, font, color)
    assert x + z <= R + .5, label
    line(x, y+2.5, x+z, y+2.5, color, .35)
    c.linkURL(url, (x, H-y-3, x+z, H-y+size+1), relative=0, thickness=0)
    return x+z


def source(y, filename, theorem, x=M):
    target = filename if filename == 'Dissections' else 'Dissections/' + filename
    return link(x, y, theorem, REPO+'/blob/main/'+target+'.lean')


def page(i, section, title):
    if i > 1:
        c.showPage()
    c.setLineJoin(1)
    c.setLineCap(1)
    rect(0, 0, W, H, PAPER)
    key = 'p'+str(i)
    c.bookmarkPage(key)
    c.addOutlineEntry(title, key, 0)
    text(M, 34, 'DISSECTIONS', 8, 'Label', TEAL, tracking=1.4)
    line(M+94, 27, M+94, 35)
    text(M+106, 34, section.upper(), 8, 'Sans', SUB, tracking=.85)
    text(R, 34, 'LEAN 4.36.0', 8.2, 'Mono', SUB, 'right')
    line(M, 46, R, 46)
    text(M, 89, title, 31, 'Roman')
    assert pdfmetrics.stringWidth(title, 'Roman', 31) <= TW
    line(M, H-47, R, H-47)
    link(M, H-27, 'kermanx / regular-polygon-dissections', REPO, 8.1, 'Mono', SUB)
    text(R, H-27, f'{i:02}  /  {N:02}', 8.8, 'Mono', TEAL, 'right')


def subtitle(y, name, x=M):
    text(x, y, name, 17, 'Bold')


def caption(x, y, name, size=9.1, color=SUB):
    text(x, y, name, size, 'Sans', color, 'center')


def tiling(n, x, y, r, walking=False, letters=False, single=None):
    v = TREES[n]
    def project(pt):
        return x+r*(pt[0]-v['shift']), y-r*pt[1]
    border = list(map(project, v['hull']))
    if walking or single is not None:
        poly(border, SILVER)
    for j, (coords, ink) in enumerate(zip(v['points'], v['colors'])):
        if (walking and j) or (single is not None and single != j):
            continue
        pts = list(map(project, coords))
        mesh([[pts[k] for k in t] for t in v['mesh']], ink)
    poly(border, None, '#41616A', .5)
    points = list(map(project, v['track']))
    if walking:
        track(points, 1.1 if letters else .8, letters)
    return points


def compact(n, x, y, r, focus=None):
    def project(pt):
        return x+r*pt[0], y-r*pt[1]
    for i, rings in enumerate(drawing(SMALL[n])):
        color = PALETTES[n][i] if focus is None or i in focus else SILVER
        mesh([list(map(project, ring)) for ring in rings], color, PAPER, .38)
    return project


def cover():
    page(1, 'Overview', 'Regular polygons in congruent parts')
    paragraph(M, 119, TW, 'Each color is one part. A single rigid motion carries it onto any other color. '
              'Every part is path-connected, even when the route between two points crosses a shared vertex.',
              13.2, 17.4, limit=141)
    for i, (n, x) in enumerate(zip(TREES, [M+78, X, R-78])):
        v = TREES[n]
        if i:
            line(x-91, 165, x-91, 570)
        text(x, 179, v['name'], 17.4, 'Roman', INK, 'center')
        caption(x, 198, str(v['k'])+' congruent parts', 10.2, TEAL)
        tiling(n, x, 296, 82 if n == 5 else 77)
        tiling(n, x, 465, 75 if n == 5 else 70, True)
        caption(x, 565, str(v['count'])+'-segment route')
    line(M, 588, R, 588)
    cuts = [M, M+185, M+288, M+415, R]
    for i, name in enumerate(['Per part', 'Triangles', 'Closed', 'Interior', 'Segments']):
        text(cuts[i], 609, name, 9, 'Label', SUB, 'left' if not i else 'right')
    for i, n in enumerate(TREES):
        v = TREES[n]
        y = 633+21*i
        line(M, y-15, R, y-15, LINE, .38)
        values = [v['name'], len(v['mesh']), 1, len(route.read(n)['groups']), '≤ '+str(v['count'])]
        for j, a in enumerate(values):
            text(cuts[j], y, a, 10.3, 'Sans' if not j else 'Mono', INK, 'left' if not j else 'right')
    paragraph(M, 704, TW, 'The two component counts refer to the closed part and to its interior. '
              'The segment bound holds for every pair of points in one closed part.', 11.6, 15.5, SUB, limit=723)
    source(756, 'Dissections', 'Dissections.connected_dissections')
    link(M+295, 756, 'Placement diagram', REPO+'/blob/main/dissections.svg')


def paths():
    page(2, 'Connectivity', 'What happens at a single vertex?')
    paragraph(M, 120, TW, 'Follow the yellow route across the decagon. At the marked point, two triangles of the '
              'same color touch only at a tip. Keeping that point lets the path pass from one triangle to the other.',
              limit=140)
    v = TREES[10]
    d = route.read(10)
    steps = route.route(d, route.graph(d), *PICKS[10])['triangles']
    ids = steps[53:55]
    assert ids == [93, 83]
    common, = set(v['mesh'][ids[0]]) & set(v['mesh'][ids[1]])
    assert sum(common in t for t in v['mesh']) == 2
    points = tiling(10, M+128, 301, 131, True, True)
    ox, oy = points[54]
    dot(ox, oy, 8.4, None, PAPER, 2.6)
    dot(ox, oy, 8.4, None, RED, 1.2)
    x0, y0 = M+287, 204
    rect(x0, y0, 232, 179, SOFT)
    p = v['points'][0][common]
    assert dist(p, v['track'][54]) < 1e-12
    def zoom(q):
        return x0 + 106 + (q[0]-p[0])*905, y0+138-(q[1]-p[1])*905
    for idx, color in zip(ids, [BLUE, BLUE]):
        poly([zoom(v['points'][0][k]) for k in v['mesh'][idx]], color, INK, .5)
    track([zoom(q) for q in v['track'][53:56]], 1.15)
    dot(*zoom(p), 4.3, RED, PAPER, 1.1)
    text(x0+106, y0+159, 'Shared vertex', 9.5, 'Label', RED, 'center')
    caption(M+128, 457, 'One part of the decagon')
    caption(x0+116, 407, 'Faces 93 and 83, enlarged')
    caption(x0+116, 424, 'Only the two incident faces are shown.', 8.1)
    line(M, 485, R, 485)
    subtitle(516, 'From a triangle chain to a path')
    paragraph(M, 542, TW, 'Pick a shared point for every consecutive pair of triangles. Join the chosen points '
              'inside each triangle by straight segments. Convexity keeps the entire route in the part.', limit=564)
    paragraph(M, 590, TW, 'In the pentagon and decagon, every point can reach a common vertex in 22 or 28 '
              'segments, respectively. In the dodecagon, each point can reach a central triangle in 22 segments. '
              'Crossing that triangle costs at most one more segment.', limit=627)
    eq(X, 659, r'22+22=44\qquad 28+28=56\qquad 22+1+22=45', 15.2, TEAL)
    paragraph(M, 693, TW, 'The demo uses breadth-first search on shared vertices. Its shortest triangle chain '
              'need not give a shortest route in the plane. The bounds above make no optimality claim.',
              11.8, 15.5, SUB, limit=727)
    source(756, 'Routes', 'Dissections.BoundedRoutes')
    link(M+295, 756, 'Exact route generator', REPO+'/blob/main/tools/route.py')


def placements():
    page(3, 'Isometries', 'One motion for the whole part')
    paragraph(M, 119, TW, 'Take a polygon of circumradius one, centered at the origin. Make a second copy with R. '
              'Keep the distinct rotations of the pair under J. Reflect the resulting set of copies with F.', limit=140)
    for j, (i, label) in enumerate([(0, 'X'), (1, 'R(X)'), (2, 'J(X)'), (8, 'F(X)')]):
        x = M+62+132*j
        tiling(12, x, 222, 55, single=i)
        eq(x, 301, label, 14)
    caption(X, 326, 'Four placements in the path-connected dodecagon construction')
    line(M, 346, R, 346)
    for pos, title in [(M, 'Construction'), (M+214, 'R(z)'), (M+356, 'J(z)'), (M+435, 'F(z)')]:
        text(pos, 368, title, 9.1, 'Label', SUB)
    rows = [
        ('Pentagon', r'e^{4\pi i/5}z+(1-e^{-2\pi i/5})/4', 'z', r'\bar z'),
        ('Decagon, connected', r'e^{-\pi i/5}z+1/2', '-z', r'\bar z'),
        ('Decagon, smaller mesh', r'e^{\pi i/5}z+e^{2\pi i/5}/2', '-z', r'\bar z'),
        ('Dodecagon, both meshes', r'e^{\pi i/6}z+(1-i)/2', 'iz', r'e^{\pi i/6}\bar z')]
    for i, (name, rotation, turn, flip) in enumerate(rows):
        y = 396+25*i
        line(M, y-17, R, y-17, LINE, .42)
        text(M, y, name, 9.6)
        eq(M+223, y, rotation, 12.5)
        eq(M+365, y, turn, 12.6)
        eq(M+445, y, flip, 12.6)
    line(M, 486, R, 486)
    subtitle(515, 'Two smaller meshes')
    paragraph(M, 539, TW, 'Allowing a disconnected part gives the two examples below. In each case the whole part '
              'moves together, including every disconnected piece.', 12.4, 16, limit=557)
    for n, x, stats in [(10, M+126, '31 triangles  ·  9 closed  ·  24 interior'),
                        (12, R-126, '17 triangles  ·  10 closed  ·  10 interior')]:
        compact(n, x, 636, 69)
        caption(x, 725, stats, 9.4)
    source(756, 'Formula', 'Decagon.placement   ·   Dodecagon.placement')
    source(756, 'DecagonPath', 'DecagonPath.placement', M+340)


def exchange():
    page(4, 'Dodecagon', 'A small cut with sixteen copies')
    paragraph(M, 119, TW, 'Start with the 17-triangle prototype. Cut out the triangle at A and reflect it across '
              'a line at 105° to the horizontal. It lands at B. Apply all sixteen motions to the modified part.',
              limit=140)
    data = family.construct([Q(2, 5)], 'cap')
    field = Field(data['d'])
    rings = [[[plane(data, field.move(m, p), True) for p in tri]
              for tri in data['prototype']] for m in data['moves']]
    palette = PALETTES[12]
    def draw(x, y, r, base=(0, 0), focus=False):
        def project(p):
            return x+r*(p[0]-base[0]), y-r*(p[1]-base[1])
        for i, region in enumerate(rings):
            color = palette[i] if i in (0, 12) or not focus else SILVER
            mesh([list(map(project, ring)) for ring in region], color)
        return project
    center = (M+127, 291)
    project = draw(*center, 127, focus=True)
    tri = family.cap(Q(2, 5))
    for j, label in enumerate('AB'):
        pts = [plane(SMALL[12], pattern.reflect(p) if j else p) for p in tri]
        pos = tuple(sum(q)/3 for q in zip(*pts))
        u, v = project(pos)
        a, b = (M+13, 178) if j == 0 else (M+213, 163)
        line(u, v, a, b, INK, .7)
        dot(u, v, 7.3, None, PAPER, 2)
        dot(u, v, 7.3, None, INK, .85)
        dot(a, b, 9, INK)
        text(a, b+3.3, label, 9.7, 'Label', PAPER, 'center')
        x, y = M+278, 165+j*133
        c.saveState()
        box = c.beginPath()
        box.rect(x, H-y-100, 242, 100)
        c.clipPath(box, stroke=0)
        draw(x+121, y+52, 1480, pos, focus=True)
        c.restoreState()
        caption(x+121, y+116, ['A   /   The orange tip replaces blue.', 'B   /   The blue tip replaces orange.'][j])
    caption(center[0], 442, 'Parts 1 and 13 in the demo')
    paragraph(M, 474, TW, 'The motions pair off. In each pair, one insert fills the other cut exactly. Eight placements '
              'reverse the base corners. A cut symmetric about the angle bisector fits either way.', limit=493)
    subtitle(531, 'The smallest diameter records the cut')
    paragraph(M, 556, TW, 'Let L be the side length of the original equilateral triangle. A cut of side tL gives '
              '11 components per part. Its reflected copy is the smallest. Different values of t produce '
              'noncongruent parts.', 12.3, 16.2, limit=591)
    eq(X, 607, r'L=(2-\sqrt{3})/\sqrt{6},\qquad 0<t\leq 1/2', 16, TEAL)
    line(M, 629, R, 629)
    subtitle(661, 'A window for any polygonal pattern')
    paragraph(M, 686, 371, 'In a fixed disk of radius L/12, a part can match any finite union of closed, '
              'nondegenerate triangles, including patterns with holes. Adding a mirrored twin preserves the '
              'exchange. Different patterns give noncongruent parts.', 12.25, 15.5, limit=735)
    x, y, r = R-61, 689, 48
    dot(x, y, r, SOFT, TEAL, .65)
    origin = plane(SMALL[12], pattern.CENTER)
    def project_mask(p):
        u, v = plane(SMALL[12], p)
        return x+r*(u-origin[0])/(L/12), y-r*(v-origin[1])/(L/12)
    for filled, cells in pattern.mask((ROOT / 'examples/heart.txt').read_text().splitlines()):
        if filled:
            poly(list(map(project_mask, cells)), BLUE, BLUE, .22)
    source(756, 'Dissections', 'dodecagon_continuum')
    source(756, 'Window', 'dodecagon_window', M+295)


def count_plot(x, y):
    dx, dy = 26.5, 20
    text(x, y, 'b / k', 9.5, 'Label', SUB, 'right')
    for k in range(1, 9):
        text(x+10+dx*(k-.5), y, k, 9.8, 'Mono', INK, 'center')
    for i in range(8):
        b = 98-i
        top = y+10+i*dy
        text(x, top+13, b, 9.8, 'Mono', INK, 'right')
        for k in range(1, 9):
            z = b-k-90
            left = x+10+(k-1)*dx
            shade = TEAL if z == 0 else '#B0DACE' if z > 0 else '#E8EDEB'
            rect(left+1, top+1, dx-2, dy-2, shade)
            if z >= 0:
                text(left+dx/2, top+13.3, z, 9.4, 'Mono', PAPER if z == 0 else INK, 'center')
            if k == 5 and b == 95:
                rect(left+.35, top+.35, dx-.7, dy-.7, None, RED, 1.5)


def counts():
    page(5, 'Dodecagon', 'Two component counts')
    paragraph(M, 120, TW, 'Let k count the connected components of a closed part and b those of its interior. '
              'With the same sixteen motions, every integer pair in the following range is attainable.',
              limit=139)
    eq(X, 176, r'k\geq 1,\qquad b\geq k+90', 22, TEAL)
    count_plot(M+25, 214)
    caption(M+126, 408, 'Numbers give the count of attached diamonds.', 8.9)
    caption(M+126, 424, 'Gray cells are outside this theorem.', 8.9)
    x = M+274
    text(x, 216, 'How each operation changes the counts', 12.7, 'Bold')
    for i, (name, a, b) in enumerate([('Start with one connected part', '1', '91'),
                                       ('Add an isolated triangle', '+1', '+1'),
                                       ('Attach a diamond at a tip', '0', '+1')]):
        y = 267+29*i
        if i == 0:
            text(R-48, y-23, 'k', 11.6, 'Italic', TEAL, 'right')
            text(R-9, y-23, 'b', 11.6, 'Italic', TEAL, 'right')
        line(x, y-15, R, y-15, LINE, .5)
        text(x, y, name, 9.6, 'Sans')
        text(R-48, y, a, 10.4, 'Mono', TEAL, 'right')
        text(R-9, y, b, 10.4, 'Mono', TEAL, 'right')
    paragraph(x, 359, 242, 'Add k − 1 triangles and a row of b − k − 90 diamonds. The first diamond touches the main '
              'body at a vertex. Each consecutive pair also shares just one tip.', 11.8, 15.4, SUB, limit=414)
    line(M, 447, R, 447)
    subtitle(478, 'A repeated diameter')
    text(R, 477, 'k = 5     b = 95', 10.2, 'Mono', RED, 'right')
    paragraph(M, 503, TW, 'Prescribe any list of k − 1 diameters strictly between 0 and L/3. Repetitions are allowed. '
              'Each small component is a triangle. The remaining component has diameter at least one.',
              size=12.4, limit=526)
    xs = [Q(1, 4), Q(1, 6), Q(1, 4), Q(1, 20)]
    colors = [RED, BLUE, RED, TEAL]
    def full(t, u):
        return M+105+364*u, 544+364*sqrt(3)*t/2
    def enlarged(t, u):
        return M+352+633*u, 548+1880*(t-1/3)
    poly([full(0, 0), full(.4, -.2), full(.4, .2)], SOFT, TEAL, .8)
    poly([full(1/3, -1/6), full(1/3, 1/6), full(.4, .2), full(.4, -.2)], '#FFF4E5', TEAL, .6)
    line(*full(0, 0), *full(.4, 0), TEAL, .5, [1.6, 2.1])
    for t in [1/3, .4]:
        line(*enlarged(t, -.1667), *enlarged(t, .1667), '#91A9A4', .5, [2.3, 2.6])
    for j, (low, high, _) in enumerate(islands.cuts(xs)):
        half = float(xs[j])/2
        for project in (full, enlarged):
            pts = [project(float(low), 0), project(float(high), -half), project(float(high), half)]
            poly(pts, colors[j], colors[j], .32)
        u, v = enlarged(float(high), half)
        line(u+4, v, M+456, v, colors[j], .45)
        eq(M+463, v+2.7, 'L/'+str(xs[j].denominator), 11.9, colors[j], 'left')
    caption(M+105, 700, 'The cut region to scale')
    caption(M+361, 700, 'Vertical spacing enlarged')
    text(M, 728, 'Two triangles have diameter L/4. The other two have diameters L/6 and L/20.', 11.9, 'Roman', SUB)
    source(756, 'Combined', 'dodecagon_prescribed_counts')
    source(756, 'Combined', 'dodecagon_component_pairs', M+295)


def metric():
    page(6, 'Dodecagon', 'Distances between shapes')
    paragraph(M, 119, TW, 'Take any finite metric space. Give each point a path-connected prototype that tiles the '
              'dodecagon in sixteen copies. After one positive rescaling, the distances between the prototypes '
              'match all the original distances exactly.', 12.8, 16.4, limit=154)
    eq(X, 191, r'\min_{g}\ d_H(gX_a,X_b)=d_H(X_a,X_b)=c\,d(a,b),\qquad c>0', 16.4, TEAL)
    paragraph(M, 228, TW, 'Hausdorff distance is the least radius that puts each set inside the other’s neighborhood. '
              'The minimum allows all translations, rotations and reflections. The original alignment attains it.',
              12.1, 16.4, SUB, limit=249)
    line(M, 268, R, 268)
    subtitle(299, 'How the connected construction works')
    paragraph(M, 324, TW, 'Fix the narrow diamond. Vary the half-widths of the others independently. Comparing opposite '
              'tips shows that no rigid motion can reduce the distance below the largest change in half-width.', 12.45, 16, limit=359)
    x, y, a = M+44, 415, 35.7
    poly([(x-32, y-23), (x, y), (x-32, y+23)], SILVER, '#82A99F', .6)
    line(x, y, x+10*a, y, '#AEC6C0', .6, [1.6, 2])
    def kite(j, width):
        cx, radius = x+(2*j+1)*a, width*a*2/sqrt(3)
        return [(cx-a, y), (cx, y-radius), (cx+a, y), (cx, y+radius)]
    for j in range(5):
        poly(kite(j, .25 if j == 0 else 1), '#C9E4DE', TEAL, 1)
        dot(x+j*2*a, y, 2.2, INK)
    poly(kite(3, 1.2), None, RED, 1.25)
    text(R-13, y-15, 'Larger', 9.3, 'Sans', RED, 'right')
    text(R-13, y-2, 'width', 9.3, 'Sans', RED, 'right')
    line(x+7*a, y-a*1.2*2/sqrt(3), R-57, y-25, RED, .6)
    caption(X, 487, 'Schematic. Touching tips preserve paths as widths change.')
    paragraph(M, 515, TW, 'Encode a point by its distances to all points. The greatest coordinate difference between '
              'two such lists is their original distance. The connected proof obtains a positive scale by compactness.',
              12.2, 15.9, limit=549)
    line(M, 565, R, 565)
    subtitle(596, 'A four-point example with an explicit scale')
    data = [list(map(int, row)) for row in csv.reader((ROOT/'examples/square.csv').read_text().splitlines())]
    assert data == [[0, 1, 2, 1], [1, 0, 1, 2], [2, 1, 0, 1], [1, 2, 1, 0]]
    pts = [(M+8, 629), (M+81, 629), (M+81, 703), (M+8, 703)]
    for a0, b0 in zip(pts, pts[1:]+pts[:1]):
        line(*a0, *b0, TEAL, 1.7)
    for i, (u, v) in enumerate(pts):
        dot(u, v, 9.5, TEAL)
        text(u, v+3.4, i+1, 9.8, 'Label', PAPER, 'center')
        for j, val in enumerate(data[i]):
            u0, v0 = M+107+24*j, 618+24*i
            rect(u0, v0, 22, 22, [SOFT, '#ADDBCE', TEAL][val])
            text(u0+11, v0+14.8, val, 10.3, 'Mono', PAPER if val == 2 else INK, 'center')
    paragraph(M+223, 629, TW-223, 'On a cycle of four unit edges, neighbors are one step apart and opposite points '
              'are two steps apart. A separate construction with isolated diamonds gives exact distances of '
              '1/1,638,400 and 1/819,200. Lean checks all 16 entries.', 12.15, 16.3, limit=716)
    source(756, 'PathMetric', 'dodecagon_path_metric')
    link(M+295, 756, 'DistanceExample.verified', REPO+'/blob/main/examples/Square.lean')


def verification():
    page(7, 'Verification', 'From coordinates to a proof')
    paragraph(M, 120, TW, 'Lean works in the real Euclidean plane. Each target is the closed convex hull of '
              'equally spaced points on the unit circle. A part is a finite union of closed triangles with '
              'positive area and disjoint interiors.', 12.8, 16.5, limit=156)
    for j, (heading, copy) in enumerate([
        ('Place each part', 'Exact coordinates specify one prototype and its isometries. Each motion acts on every '
         'triangle in that part. Each copy has the same positive, finite area.'),
        ('Cancel the interior edges', 'Oriented seams cancel, including subdivided edges. Counting crossings of '
         'a horizontal ray gives the outer polygon’s count. This excludes interior overlap. Closedness recovers '
         'all boundary points.'),
        ('Check connectivity', 'Shared vertices certify paths in the closed part. Grouping triangles across '
         'shared edge segments identifies the connected components of its interior.'),
        ('Check the proof dependencies', 'Lean checks 79 named theorems and a separate four-point example. '
         'The only axioms used are propext, Classical.choice and Quot.sound.')]):
        y = 192+83*j
        text(M, y, f'0{j+1}', 10.5, 'Mono', TEAL)
        subtitle(y, heading, M+36)
        paragraph(M+36, y+23, TW-36, copy, 12.1, 15.6, limit=y+55)
    line(M, 519, R, 519)
    subtitle(550, 'Reproduce the checks')
    rect(M, 565, TW, 57, SOFT)
    text(M+14, 587, './check.sh', 10, 'Mono', TEAL)
    text(M+14, 606, 'python3 tools/kernels.py --input Dissections.ndjson.xz', 10, 'Mono', TEAL)
    paragraph(M, 645, TW, 'The first command builds from source and replays the proof in a fresh Lean kernel. '
              'The second checks the exported proof with six checkers. The diagrams use rounded coordinates.',
              11.8, 15.8, SUB, limit=668)
    subtitle(699, 'Attribution')
    paragraph(M, 721, TW, 'The pentagon builds on dtq1997’s construction. We kept its four motions and used its '
              'coordinates to start the search for a path-connected part. No claim of priority or optimality is made.',
              11.9, 15.2, limit=739)
    link(M, 756, 'dtq1997/pentagon-in-four', ORIGIN+'/tree/'+SHA)
    link(M+295, 756, 'Proofs and logs', REPO+'/blob/main/VALIDATION.md')


def render():
    global c
    # Keep the PDF reproducible, including its release date.
    os.environ.setdefault('SOURCE_DATE_EPOCH', str(timegm((2026, 12, 22, 0, 0, 0))))
    c = canvas.Canvas(str(ROOT/'note.pdf'), pagesize=(W, H), pageCompression=1, invariant=1, lang='en')
    c.setTitle('Regular polygons in congruent parts')
    c.setAuthor('kermanx')
    c.setCreator('tools/report.py')
    c.setSubject('Path-connected dissections and dodecagon families in Lean 4')
    for f in [cover, paths, placements, exchange, counts, metric, verification]:
        f()
    c.save()
    if '--posters' in sys.argv:
        import pymupdf
        with pymupdf.open(ROOT / 'note.pdf') as doc:
            for idx, name in [(0, 'paths'), (2, 'overview')]:
                doc[idx].get_pixmap(matrix=pymupdf.Matrix(4, 4), alpha=False).save(
                    ROOT/'figures'/(name+'.png'))


if __name__ == '__main__':
    render()
