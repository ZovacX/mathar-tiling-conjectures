#!/usr/bin/env python3
"""Compare the saved Table 55 fixture to a copy of the original arXiv HTML."""
import argparse
import json
import re
from pathlib import Path
from xml.etree import ElementTree


def table(fragment):
    match = re.search(r'<table\b.*?</table>', fragment, re.DOTALL)
    return ElementTree.fromstring(match.group())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('html', type=Path, help='arXiv:1311.6135v1 HTML')
    source = parser.parse_args().html.read_text()
    section = source.split('<figure id="S5.T55"', 1)[1].split('</figure>', 1)[0]
    rows = [[int(''.join(cell.itertext()).strip()) for cell in row]
            for row in table(section).findall('./tbody/tr')]
    expected = []
    for line in Path(__file__).with_name('mathar_table55.txt').read_text().splitlines():
        if line and not line.startswith('#'):
            row = list(map(int, line.split()))
            expected.append(row + [0] * (17 - len(row)))
    if len(rows) != 18 or rows != expected:
        raise ValueError('arXiv Table 55 differs from the local fixture')

    formulas = {}
    for eq in range(51, 57):
        start = source.index(f'<table id="S5.E{eq}"')
        math = table(source[start:]).find('.//math')
        formulas[str(eq)] = math.attrib['alttext']
    print(json.dumps({'arxiv_version': '1311.6135v1', 'table': 55, 'rows': len(rows),
                      'verified_numeric_counts': len(rows) * 16, 'original_equations': formulas}, indent=2))


if __name__ == '__main__':
    main()
