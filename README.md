# Mathar’s five-row tiling conjectures

In 2013, Richard J. Mathar proposed six formulas for tiling a five-row board with $2\times3$ rectangles. Flipping or rotating the entire board gives the same tiling. One formula counts all tilings up to these symmetries. The other five count tilings with exactly zero, one, two, three or four points where four tiles meet. This repository proves all six for every board length. [Original paper, Conjectures 25–30](https://arxiv.org/html/1311.6135v1#S5.SS2) · [Research note and proof](proofs/mathar-width-five.md)

## How the count works

Every tiling consists of six-column blocks, each with one of two orientations. Mark a boundary with a `1` if four tiles meet there and a `0` otherwise. A `1` keeps the next block in the same orientation. A `0` switches it. Knowing the first block and the marks therefore determines the whole board. Flipping the board top to bottom exchanges the two choices of first block. Flipping it end to end reverses the marks.

A tiling of a $5\times6m$ board with $m\ge1$ therefore corresponds, up to symmetry, to a binary string of length $m-1$ read from either end. The number of `1`s is exactly the number of crossings. For example, on a $5\times24$ board, `100` and `001` describe the same one-crossing tiling, while `010` describes the other. This identification gives every entry of Mathar’s Table 55 as an entry of Losanitsch’s triangle. Mathar had already described the block structure, and the triangle and its column formulas were known before 2013. A literature and citation search through 1 December 2026 found no earlier proof applying them to these six conjectures. [Research note](proofs/mathar-width-five.md) · [Historical evidence](sources.md)

![A five-by-twenty-four tiling with seam marks 100 and its reflected copy with marks 001](assets/tiling-marks.svg)

Each letter labels a six-column block. A and B exchange the two tile heights. Only the red point touches four distinct rectangles.

## What was checked

| Method | Scope |
|---|---|
| Human proof | A bijection for every length and crossing count. Counting palindromic mark strings proves all six formulas and gives a binomial formula for every column. [Proof](proofs/mathar-width-five.md) |
| Lean 4.19.0 and Mathlib | Starts with local rectangle coverings, counts their actual symmetry orbits and proves the six stated generating functions. The formal counting proof removes the two outer bits of a string. All six compiled theorems use only `propext`, `Classical.choice` and `Quot.sound`. [Geometric count](lean/Research/BoardCount.lean) · [Conjectures 25–30](lean/Research/Conjectures.lean) · [Axiom audit](experiments/mathar_axioms.txt) |
| Direct grid search | Placed individual rectangles on every board of length 0–60. All 2,047 tilings, grouped into 559 geometric classes, agreed with the formula. Two definitions of a crossing agreed. [Program](experiments/mathar_exact_cover.py) · [Output](experiments/mathar_exact_cover.json) |
| Source and arithmetic checks | All 288 published counts and totals in Table 55 matched. Expanding the six original rational functions through board length 960 gave 966 matching coefficients in $x=z^6$. [Comparison](experiments/mathar_series.json) · [Equations extracted from arXiv](experiments/mathar_source.json) |

See the [statement audit](AUDIT.md) for the equation-by-equation comparison and the geometric interpretation of the Lean model. The general binomial formula in the note has a human proof. The six conjectured generating functions have compiled Lean proofs.

## Reproduce

Use Python 3.9 or later with its standard library, Git, Bash, and Lean with Lake. The toolchain is pinned to Lean 4.19.0. The [Lake manifest](lean/lake-manifest.json) pins Mathlib and its dependencies. From the repository root, the following downloads the free dependency cache on a fresh checkout. It uses the Lean interpreter so the same command also works on Apple silicon machines with a newer macOS linker.

```sh
cd lean
export MATHLIB_NO_CACHE_ON_UPDATE=1
lake build mathlib/+Cache.Main:olean
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get \
  Mathlib.RingTheory.PowerSeries.NoZeroDivisors Mathlib.RingTheory.Localization.FractionRing \
  Mathlib.Tactic.Ring Mathlib.Tactic.LinearCombination Mathlib.Data.Finset.Card \
  Mathlib.Data.List.Nodup Mathlib.Data.List.Induction
cd ..
bash experiments/verify_mathar.sh
```

The last command compares fresh numerical results with the saved outputs, builds the proof, and repeats the axiom audit. A successful run exits zero. To inspect the printed axioms directly, run `lake env lean Audit.lean` from `lean/`. To run the numerical checks alone, run `python3 experiments/mathar_exact_cover.py` and `python3 experiments/mathar_series.py` from the repository root.

To compare the saved fixture directly with the author's online table, run the following from the repository root. The default verification above works offline once the dependencies are present.

```sh
set -eo pipefail
research_html=$(mktemp)
curl -fsSL https://arxiv.org/html/1311.6135v1 -o "$research_html"
python3 experiments/check_mathar_source.py "$research_html" | diff - experiments/mathar_source.json
```

## Rebuild the figure

The diagram generator uses integer tile coordinates. It checks the marked corners and the end-to-end reflection before emitting the SVG.

```sh
set -eo pipefail
python3 assets/draw_tilings.py | diff - assets/tiling-marks.svg
```

## Attribution and licence

GPT-6.2 Astra assisted with the mathematical investigation, proof writing, Lean formalization, verification programs, and repository preparation. The priority search is documented by the project. Independent confirmation of priority and external peer review remain outstanding. [Literature review](sources.md) · [X announcement](announcement.md)

The MIT licence covers the original project code. See the [licence](LICENSE) and [third-party notices](NOTICE.md) for scope and attribution.
