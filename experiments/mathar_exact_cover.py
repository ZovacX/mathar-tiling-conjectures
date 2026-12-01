#!/usr/bin/env python3
"""Enumerate grid placements directly. No slab or word model is used."""
import json
from collections import Counter


def counts(length):
    height = 5
    cells = height * length
    occupied_all = (1 << cells) - 1
    placements = [[] for _ in range(cells)]
    for w, h in [(2, 3), (3, 2)]:
        for x in range(length - w + 1):
            for y in range(height - h + 1):
                indices = [(x + i) * height + y + j for i in range(w) for j in range(h)]
                mask = sum(1 << cell for cell in indices)
                for cell in indices:
                    placements[cell].append((mask, (x, y, w, h)))

    chosen = []
    orbits = {}
    labelled = 0

    def visit(mask):
        nonlocal labelled
        if mask != occupied_all:
            empty = occupied_all ^ mask
            cell = (empty & -empty).bit_length() - 1
            for rectangle_mask, rectangle in placements[cell]:
                if mask & rectangle_mask == 0:
                    chosen.append(rectangle)
                    visit(mask | rectangle_mask)
                    chosen.pop()
            return

        labelled += 1
        images = {tuple(sorted((length - x - w if flip_x else x,
                                height - y - h if flip_y else y, w, h)
                               for x, y, w, h in chosen))
                  for flip_x in (False, True) for flip_y in (False, True)}
        key = min(images)
        if key not in orbits:
            corners = Counter((x + dx, y + dy) for x, y, w, h in chosen
                              for dx in (0, w) for dy in (0, h))
            junctions = sum(value == 4 for value in corners.values())
            # A separate local definition tests four distinct incident tile owners.
            owners = {(i, j): k for k, (x, y, w, h) in enumerate(chosen)
                      for i in range(x, x + w) for j in range(y, y + h)}
            four_owners = sum(len({owners[i, j], owners[i-1, j], owners[i, j-1],
                                   owners[i-1, j-1]}) == 4
                              for i in range(1, length) for j in range(1, height))
            assert junctions == four_owners
            orbits[key] = junctions, len(images)

    visit(0)
    assert sum(size for _, size in orbits.values()) == labelled
    histogram = Counter(t for t, _ in orbits.values())
    return {"length": length, "tilings": labelled, "orbits": len(orbits),
            "by_crossings": [histogram[t] for t in range(max(histogram, default=-1) + 1)]}


if __name__ == '__main__':
    print(json.dumps([counts(n) for n in range(61)], separators=(',', ':')).replace('},{', '},\n{'))
