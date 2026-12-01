# Fidelity of the six formal statements

The comparison uses the versioned 2013 preprint, §1 and §5.2, equations (51)–(56). The table shows the printed expressions with the single substitution $x=z^6$. Each Lean statement uses $z$ itself, so that the exponent measures the board length in unit columns. The following six comparisons agree in their selections, numerators, denominators and constant terms. [Source](https://arxiv.org/html/1311.6135v1#S5.SS2) · [Original TeX extracted from arXiv](experiments/mathar_source.json) · [Theorem statements](lean/Research/Conjectures.lean)

| Mathar | Lean theorem | Selection | Right-hand side |
|---|---|---|---|
| 25, (51) | `Mathar.conjecture25` | `none`, all covers up to congruence | $(1+1/(1-2x))/4+(1+x)/(2(1-2x^2))$ |
| 26, (52) | `Mathar.conjecture26` | `some 0` | $1/(1-x)$ |
| 27, (53) | `Mathar.conjecture27` | `some 1` | $x^2/((1+x)(1-x)^2)$ |
| 28, (54) | `Mathar.conjecture28` | `some 2` | $x^3/((1+x)(1-x)^3)$ |
| 29, (55) | `Mathar.conjecture29` | `some 3` | $x^4(1+x^2)/((1+x)^2(1-x)^4)$ |
| 30, (56) | `Mathar.conjecture30` | `some 4` | $x^5(1+x^2)/((1+x)^2(1-x)^5)$ |

## What the coefficients count

1. **Board and tiles.** `boards n` enumerates sequences of five-row column profiles. A profile gives the order of the two height bands and the horizontal offsets within their rectangles. Lean proves that heights 2 and 3 summing to five have only the two stated orders, and that the six phase values cover each possible pair of offsets exactly once. The left edge starts both bands at offset zero. Inside a rectangle, the next cell must keep its base and width and advance one offset. An ending tile permits a fresh rectangle. The right edge closes both tiles. The slab decomposition follows from these local rules. [Geometry](lean/Research/Geometry.lean)
2. **Four distinct tiles.** At each interior vertical cut, `crossings` checks the four possible interior row boundaries. It requires a horizontal seam on both sides and an ending tile in both incident rows on the left. The seam distinguishes the two owners on each side, and the endings separate left from right. Thus each counted vertex touches four rectangles. Lean proves that summing these vertices gives the number of equal adjacent slab orientations. [Geometry](lean/Research/Geometry.lean)
3. **Congruence.** `orbit` forms the set of images under the two axial reflections, their composition and the identity. Finite sets collapse duplicate images, including symmetric covers. A tileable positive length is a multiple of six, so the board cannot be square. Its full symmetry group has precisely these four elements. The only positive square board under consideration has length five and admits no tiling. Lean verifies the reflection formulas on cells and the resulting orbit classification. [Words](lean/Research/Words.lean) · [Orbit count](lean/Research/BoardCount.lean)
4. **Quantifiers and algebra.** `classes n p` selects covers by their geometric junction count, takes the set of orbits and counts it. `gridSeries p` uses this cardinality for each natural degree, including zero. The empty board contributes one to the total and zero-crossing series only. Untileable lengths contribute zero. `generating` embeds this series into the fraction field of rational formal power series. Lean proves the embedding injective and the denominators used for division nonzero. The printed denominators have nonzero constant term, so their quotients have unique formal series expansions. Equality gives every coefficient, without truncation. [Series](lean/Research/Series.lean) · [Identities](lean/Research/Conjectures.lean)

## Boundary of the formalization

The translation from Mathar’s ordinary grid rectangles to the chosen profile encoding is a mathematical modeling argument. Reading any covering column by column gives its band order and offsets. Conversely, start a rectangle wherever a band has offset zero. The local continuation rule carries its full height across exactly its width, and the boundary conditions close each rectangle. This reconstructs a unique cover. The geometric fact about the isometries of a nonsquare Euclidean rectangle is also used when interpreting the four images. The repository does not contain a Lean equivalence to a second, independently specified type of coordinate exact covers or to Euclidean isometries.

Within the profile model Lean proves the all-length orbit classification and all six identities. The human proof obtains the general binomial and gap-vector formulas for arbitrary crossing count by counting palindromes. The formal derivation counts canonical strings from their two ends. The Python placement search supplies an independent finite test of the modeling argument through length 60. The axiom audit checks transitive dependencies and rejects any outside the three listed Lean foundations. [Human proof](proofs/mathar-width-five.md) · [Exact-cover search](experiments/mathar_exact_cover.py) · [Axiom report](experiments/mathar_axioms.txt)

## Standalone reproduction on 1 December 2026

The release was tested with Lean 4.19.0 (commit `6caaee842e94`), Mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`, and Python 3.9.6 on macOS arm64. The build started with just the pinned third-party packages and their compiled dependencies. All seven local proof modules built from source in this repository.

The 18-declaration axiom check passed and its printed transcript matched the saved output byte for byte. The direct enumeration reproduced 2,047 covers in 559 symmetry classes across lengths 0–60. The comparison script reproduced 966 coefficients through length 960, and all 288 printed counts and totals agreed with an independently downloaded copy of Table 55. The six TeX expressions extracted from that download matched the saved source record. Regenerating the figure reproduced the SVG exactly.
