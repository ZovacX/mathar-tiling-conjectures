#!/usr/bin/env python3
"""Cross-check original series, published table, and independent coordinate enumeration."""
import json
from fractions import Fraction
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent


def row(n):
    if n == 0:
        return [1]
    if n % 6:
        return []
    length = n // 6 - 1
    result = []
    for ones in range(length + 1):
        fixed = 0 if length % 2 == 0 and ones % 2 else comb(length // 2, ones // 2)
        total = comb(length, ones) + fixed
        assert total % 2 == 0
        result.append(total // 2)
    return result


def multiply(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def power(a, exponent):
    result = [1]
    for _ in range(exponent):
        result = multiply(result, a)
    return result


def coefficients(num, den, bound):
    values = []
    for i in range(bound + 1):
        rhs = num[i] if i < len(num) else 0
        rhs -= sum(den[j] * values[i-j] for j in range(1, min(i+1, len(den))))
        values.append(Fraction(rhs, den[0]))
    return values


def conjectured_series(bound):
    # Equations (51)-(56) in x=z^6, transcribed independently of the counting formula.
    first = coefficients([1], [1, -2], bound)
    second = coefficients([1, 1], [1, 0, -2], bound)
    yield [(int(i == 0) + first[i]) / 4 + second[i] / 2 for i in range(bound + 1)]
    yield coefficients([1], [1, -1], bound)
    for shift, numerator, plus, minus in [(2, [1], 1, 2), (3, [1], 1, 3),
                                           (4, [1, 0, 1], 2, 4), (5, [1, 0, 1], 2, 5)]:
        den = multiply(power([1, 1], plus), power([1, -1], minus))
        yield coefficients([0] * shift + numerator, den, bound)


def main():
    grid = json.loads((HERE / 'mathar_exact_cover.json').read_text())
    assert [r['length'] for r in grid] == list(range(61))
    for r in grid:
        predicted = row(r['length'])
        assert predicted == r['by_crossings'] and sum(predicted) == r['orbits'], r
        assert r['tilings'] == (2 ** (r['length']//6) if r['length'] % 6 == 0 else 0)

    checked = 0
    for line in (HERE / 'mathar_table55.txt').read_text().splitlines():
        if not line or line.startswith('#'):
            continue
        n, total, *printed = map(int, line.split())
        assert n == 6 * (checked + 1) and len(printed) <= 15
        values = row(n)
        assert sum(values) == total and (values + [0]*15)[:15] == printed + [0]*(15-len(printed)), n
        checked += 1
    assert checked == 18

    bound = 160
    original = list(conjectured_series(bound))
    for m in range(bound + 1):
        values = row(6*m)
        assert [column[m] for column in original] == [sum(values)] + (values + [0]*5)[:5], m

    print(json.dumps({'direct_board_lengths': [0, 60], 'direct_oriented_tilings': sum(r['tilings'] for r in grid),
                      'direct_geometric_orbits': sum(r['orbits'] for r in grid), 'table_55_numeric_entries': checked*16,
                      'source_equations': [51, 52, 53, 54, 55, 56], 'series_through_board_length': 6*bound,
                      'coefficients_compared_in_x': len(original)*(bound+1)}, indent=2))


if __name__ == '__main__':
    main()
