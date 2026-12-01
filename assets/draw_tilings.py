#!/usr/bin/env python3
"""Write the example as an SVG. All coordinates come from rectangles in the grid."""
from collections import Counter

UNIT = 28
LEFT = 94
WIDTH = 24
WORD = 'AABA'


def tiles(word):
    for i, letter in enumerate(word):
        top = 2 if letter == 'A' else 3
        for y, h in [(0, top), (top, 5 - top)]:
            w = 5 - h
            for x in range(0, 6, w):
                yield (6 * i + x, y, w, h)


def label(x, y, msg, size=17, anchor='middle', color='#213e46'):
    return (f'<text x="{x}" y="{y}" font-size="{size}" text-anchor="{anchor}" '
            f'fill="{color}">{msg}</text>')


def panel(word, top):
    lines = []
    rectangles = list(tiles(word))
    corners = Counter((x+dx, y+dy) for x,y,w,h in rectangles
                      for dx in (0,w) for dy in (0,h))
    crossings = {p for p,n in corners.items() if n == 4}
    bits = [int(a == b) for a,b in zip(word, word[1:])]
    assert {x for x,_ in crossings} == {6*i for i,b in enumerate(bits, 1) if b}
    assert len(crossings) == sum(bits)
    for x,y,w,h in rectangles:
        fill = '#dfefec' if h == 2 else '#f7eddd'
        lines.append(f'<rect x="{LEFT+x*UNIT}" y="{top+y*UNIT}" width="{w*UNIT}" '
                     f'height="{h*UNIT}" fill="{fill}" stroke="#294852" stroke-width="2"/>')
    for i,s in enumerate(word):
        lines.append(label(LEFT+(6*i+3)*UNIT, top-9, s, 16))
    for x,y in sorted(crossings):
        lines.append(f'<circle cx="{LEFT+x*UNIT}" cy="{top+y*UNIT}" r="7" '
                     'fill="#ad4131" stroke="white" stroke-width="2"/>')
    for i,bit in enumerate(bits,1):
        lines.append(label(LEFT+6*i*UNIT, top+5*UNIT+24, bit, 20,
                           color='#a23528' if bit else '#213e46'))
    return lines


def main():
    assert sorted(tiles(WORD[::-1])) == sorted((WIDTH-x-w,y,w,h) for x,y,w,h in tiles(WORD))
    lines = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 860 510" role="img" '
             'aria-labelledby="title desc" font-family="system-ui, sans-serif">',
             '<title id="title">One tiling read from either end</title>',
             '<desc id="desc">Two five-by-twenty-four boards are mirror images. '
             'Slabs A A B A have marks 100. Slabs A B A A have marks 001. '
             'Each red dot is the only four-tile crossing in its board.</desc>',
             '<rect width="860" height="510" fill="#ffffff"/>',
             label(LEFT,33,'One tiling read from either end',25,'start'),
             *panel(WORD,78), label(LEFT,278,'Reflected end to end',19,'start'),
             *panel(WORD[::-1],314),
             label(LEFT,503,'1 = four tiles meet      ·      0 = no crossing at this boundary',16,'start'), '</svg>']
    print('\n'.join(lines))


if __name__ == '__main__':
    main()
