# Theorem 1.12 · Positivity of the point-to-plane partition function

[Numbered index](../numbers.html#n1.12) · [DP, Theorem 1.12]

Reader’s guide · Paths and partition functions · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer
#check DirectedPolymer.pointToPlanePartitionFunction_pos
```

[Dependency map](../maps/DirectedPolymer.pointToPlanePartitionFunction_pos.html) · [Text](../maps/DirectedPolymer.pointToPlanePartitionFunction_pos.md) · [Data](../maps/DirectedPolymer.pointToPlanePartitionFunction_pos.json)

## Mathematical statement

**Assumptions**

The endpoint is fixed for the point-to-point function and unrestricted for the point-to-plane function. Use finite positive site weights.

For every step law and every field of finite strictly positive site weights, the point-to-plane partition function is strictly positive. The result gives no upper bound.

## Comparison with the literature

**Different setting**

The countable path sum allows arbitrary lattice increments. The endpoint is free in these two results.

[Compare by topic](../comparisons.html#n1.12)

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Two copies used for meeting probabilities start together.
- For times m ≤ n, a path starting at x at time m collects the weights of its arrivals at times m + 1 through n. A free endpoint means summing over all terminal sites.

## Scope

- A fixed endpoint can be unreachable. To divide by the free partition function in a probability law, its finiteness is required.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Foundations.PointToPlanePartitionFunctionPositive

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer
```

## Separate positivity from finiteness

For a free endpoint positivity does not require finite support. The example proves both conclusions for finite support.

```lean
import DirectedPolymer.FiniteVolume

open DirectedPolymer
open scoped ENNReal

example {d : ℕ+} (p : PMF (LatticeSite d)) (hp : p.support.Finite)
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (h : m ≤ n) (x : LatticeSite d) :
    0 < pointToPlanePartitionFunction p w m n h x ∧
    pointToPlanePartitionFunction p w m n h x ≠ ∞ := by
  exact ⟨pointToPlanePartitionFunction_pos p w m n h x,
    pointToPlanePartitionFunction_ne_top_of_finite_support p hp w m n h x⟩
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem pointToPlanePartitionFunction_pos {d : ℕ+}
    (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d) :
    0 < pointToPlanePartitionFunction p w m n hmn x
```

## Related results

- [Theorem 1.16 · Finiteness of the point-to-plane partition function for finitely supported steps](../results/DirectedPolymer.pointToPlanePartitionFunction_ne_top_of_finite_support.md) · Paths and partition functions
- [Theorem 1.2 · Endpoint distribution of a finite polymer](../results/DirectedPolymer.polymerMeasure_endpoint_probability.md) · Paths and partition functions
- [Theorem 6.12 · Reachable endpoints and positivity of the partition function](../results/DirectedPolymer.pointToPointPartitionFunction_pos_iff.md) · Visits and overlap
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · Paths and partition functions
- [Definition 1.13 · Polymer measure on paths](../results/DirectedPolymer.polymerMeasure.md) · Paths and partition functions

## Cite this result

[DP, Theorem 1.12] · `\cite[Theorem~1.12]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 1.12 in the bibliography](../bibliography.html?q=1.12)

- [Erik Bates · §1.1, (1.1), p. 2, and the partition function on p. 3 (Bat18)](../bibliography.html#Bat18-sa)
- [Francis Comets, Vincent Vargas · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273 (CV06)](../bibliography.html#CV06-sa)

Comets and Vargas split the polymer at an intermediate time. The countable path sum and normalization used here also cover arbitrary increment probabilities. A fixed endpoint and a free endpoint give different partition functions.

**Comparison** · Francis Comets, Vincent Vargas · [Majorizing multiplicative cascades for directed polymers in random media](https://alea.impa.br/articles/v2/02-11.pdf) · [ALEA, Latin American Journal of Probability and Mathematical Statistics 2 (2006), 267–277](https://alea.impa.br/articles/v2/02-11.pdf) · [Article text](https://alea.impa.br/articles/v2/02-11.pdf#page=4) · [arXiv math/0510525v1](https://arxiv.org/pdf/math/0510525v1)

Published version · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273 · arXiv math/0510525v1 · (2.1)–(2.2), p. 3 and proof of Theorem 3.3, (3.4), pp. 7–8 · The line after (2.1) in arXiv v1, p. 3, reverses the starting site and endpoint of the walk. It gives the direction from x to 0. The journal, p. 270, defines Wₙ(x) for a walk from 0 to x, as required by (2.2) and used in the library. Both editions use (3.4) for the fractional moment inequality. The paper treats simple random walk. For a general step law, the countable sums also need justification.

The split sums over an intermediate site. The walk starts at the origin. Each step weights the arrival, including the last. For the fractional moment bound, split into independent time blocks and use subadditivity of the power between zero and one.

**Model background** · Erik Bates · [Localization of directed polymers with general reference walk](https://doi.org/10.1214/18-ejp158) · [Electronic Journal of Probability 23 (2018), paper 30, 1–45](https://doi.org/10.1214/18-ejp158) · Published text · [arXiv 1708.03713v4](https://arxiv.org/pdf/1708.03713v4)

Published version · §1.1, (1.1), p. 2, and the partition function on p. 3 · arXiv 1708.03713v4 · §1.1, (1.1) and the definitions following it, p. 2 · The model starts on p. 2 in both versions. The journal continues the definitions on p. 3.

The sum in the paper explains the convention. Positivity of the full sum follows from a path of positive probability. For finite step support only finitely many paths contribute at a fixed duration. These are separate elementary deductions.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**F. Comets and V. Vargas**. Majorizing multiplicative cascades for directed polymers in random media. Journal article · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273. Passage checked. The simple-walk decomposition cuts a normalized path at a deterministic time. In the fractional moment argument one sums the endpoint contributions after raising each to a power less than one. The library also gives deterministic identities with arbitrary positive weights, infinite sums and a separate endpoint criterion.

- Francis Comets, Vincent Vargas · [Majorizing multiplicative cascades for directed polymers in random media](https://alea.impa.br/articles/v2/02-11.pdf) · [ALEA, Latin American Journal of Probability and Mathematical Statistics 2 (2006), 267–277](https://alea.impa.br/articles/v2/02-11.pdf) · [arXiv math/0510525v1](https://arxiv.org/pdf/math/0510525v1) · [Article text](https://alea.impa.br/articles/v2/02-11.pdf) · [Passage](https://alea.impa.br/articles/v2/02-11.pdf#page=4)

**E. Bates**. Localization of directed polymers with general reference walk. Electronic Journal of Probability 23, paper 30 · §1.1, pp. 2–3 · Proposition 2.1 and Lemmas 2.2–2.3, pp. 9–10 · Proposition 2.4 and Remark 2.5, p. 11. Passage checked. Bates excludes deterministic steps and constant disorder. In §2.1 he assumes finite exponential moments at both β and −β. The expected logarithm is superadditive. In its lower bound on p. 10 each step contributes the same mean, so the bound must include the duration. The threshold in §2.2 concerns the gap between annealed and quenched free energy. The library uses weaker moment assumptions for several results.

- Erik Bates · [Localization of directed polymers with general reference walk](https://doi.org/10.1214/18-ejp158) · [Electronic Journal of Probability 23 (2018), paper 30, 1–45](https://doi.org/10.1214/18-ejp158) · [arXiv 1708.03713v4](https://arxiv.org/pdf/1708.03713v4) · [Passage](https://doi.org/10.1214/18-ejp158)

## Proof idea

Choose a step of positive probability and repeat it throughout the interval. The resulting path has positive reference probability and strictly positive weight, so its contribution alone gives a positive lower bound.

## Lean implementation

The finite-path construction uses Mathlib probability mass functions and extended nonnegative sums.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/paths.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.pointToPlanePartitionFunction_pos.json)
