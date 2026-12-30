# Theorem 11.1 · Convex order by excess above a threshold

[Numbered index](../numbers.html#n11.1) · [DP, Theorem 11.1]

Reader’s guide · Convex order and disorder phases · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.PolymerComparisons.A1
#check DirectedPolymer.convexOrder_iff_integral_posPart_le
```

[Dependency map](../maps/DirectedPolymer.convexOrder_iff_integral_posPart_le.html) · [Text](../maps/DirectedPolymer.convexOrder_iff_integral_posPart_le.md) · [Data](../maps/DirectedPolymer.convexOrder_iff_integral_posPart_le.json)

## Mathematical statement

**Assumptions**

Both measures are probability laws on the real line with finite first moments.

For integrable laws, convex order is equivalent to equality of means and an inequality at every real threshold. The smaller law has no larger expected excess above that threshold.

## Comparison with the literature

**Corresponding formulation**

Shaked and Shanthikumar compare integrated upper tails for laws with equal means. Integrating the tail above a threshold gives the expected excess above it, as used here.

[Compare by topic](../comparisons.html#n11.1)

## Setting and notation

- A smaller law in convex order has smaller or equal expectation for every admissible convex function. The two means agree.

## Scope

- Weak inequalities in convex order allow equality in distribution.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.PolymerComparisons.A1

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.PolymerComparisons.A1
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem convexOrder_iff_integral_posPart_le : (
∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (hμ : Integrable (id : ℝ → ℝ) μ) (hν : Integrable (id : ℝ → ℝ) ν),
  ConvexOrder μ ν ↔
    (∫ r, r ∂μ) = (∫ r, r ∂ν) ∧
    ∀ a : ℝ, (∫ r, max (r - a) 0 ∂μ) ≤ ∫ r, max (r - a) 0 ∂ν
)
```

## Related results

- [Definition 11.4 · Convex order of probability measures](../results/DirectedPolymer.ConvexOrder.md) · Convex order and disorder phases
- [Theorem 11.5 · Convex order by truncated means](../results/DirectedPolymer.convexOrder_iff_integral_min_ge_of_nonneg.md) · Convex order and disorder phases
- [Theorem 11.2 · Convex order of normalized partition functions as inverse temperature varies](../results/DirectedPolymer.convexOrder_of_inverseTemperature_le.md) · Convex order and disorder phases
- [Theorem 11.3 · Transfer of disorder phases by convex order](../results/DirectedPolymer.disorderPhases_of_convexOrder.md) · Convex order and disorder phases

## Cite this result

[DP, Theorem 11.1] · `\cite[Theorem~11.1]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 11.1 in the bibliography](../bibliography.html?q=11.1)

- [Hubert Lacoin · Section 5.2, equations (5.7)–(5.8) (Lac26)](../bibliography.html#Lac26-r1)
- [Moshe Shaked, J. George Shanthikumar · Theorem 3.A.1(a) (SS07)](../bibliography.html#SS07-r2)

For laws with finite first moments, compare the two means and the expected excesses above each real threshold. Lacoin uses this criterion for polymer weights.

**Convex order by integrated upper tails** · Moshe Shaked, J. George Shanthikumar · [Stochastic Orders](https://doi.org/10.1007/978-0-387-34675-5) · [Springer Series in Statistics, Springer (2007)](https://doi.org/10.1007/978-0-387-34675-5) · Book · [Chapter 3](https://doi.org/10.1007/978-0-387-34675-5_3)

§3.A.1, Theorem 3.A.1(a), p. 110, with (3.A.5) and (3.A.7)

For laws with equal means the book compares the integrals of their upper tails from each threshold to infinity. This integral is the expectation of the positive part of the difference between the variable and the threshold. Indeed, integrate the indicator that the variable exceeds the running level and use Tonelli’s theorem.

**Application to polymer weights** · Hubert Lacoin · [The localization transition for the directed polymer in a random environment is smooth](https://doi.org/10.5802/pmihes.28) · [Publications Mathématiques de l’IHÉS, online first (2026), 1–27](https://doi.org/10.5802/pmihes.28) · [Article text](https://pmihes.centre-mersenne.org/item/10.5802/pmihes.28.pdf#page=16) · [arXiv 2505.13382v2](https://arxiv.org/pdf/2505.13382v2)

Published version · §5.2, (5.7)–(5.8), p. 15, and [39], p. 27 · arXiv 2505.13382v2 · §5.2, (30)–(31) and Lemmas 5.1–5.2, pp. 16–17 · The two equations were renumbered. The lemmas illustrate the use of this order for polymers.

Lacoin assumes equal means and compares nonnegative convex functions. Subtract a supporting affine function from an integrable convex function to make it nonnegative. Conversely, approximate a nonnegative convex function from below by successive maxima of zero and supporting lines at a dense sequence of points. Each maximum is integrable for both laws. Monotone convergence gives the comparison even for infinite expectations.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Lacoin · Junk (2020, 2022)**. Convex order and comparison of polymer laws. Lacoin, §5.2, (5.7)–(5.8), p. 15, and Lemmas 5.1–5.2, p. 16 · Junk (2020), Theorem 1 and Corollary 1, p. 99, and Corollary 2, p. 101 · Junk (2022), Theorem 1.1(i), p. 1089, and (8), p. 1091. Comparison from the recorded source review. Lacoin compares site weights. Junk compares walks by adding an independent walk. These are different ways to order partition functions. The criterion for an all-time maximum has separate hypotheses.

- Hubert Lacoin · [The localization transition for the directed polymer in a random environment is smooth](https://doi.org/10.5802/pmihes.28) · [Publications Mathématiques de l’IHÉS, online first (2026), 1–27](https://doi.org/10.5802/pmihes.28) · [arXiv 2505.13382v2](https://arxiv.org/pdf/2505.13382v2) · [Article text](https://pmihes.centre-mersenne.org/item/10.5802/pmihes.28.pdf) · [Passage](https://pmihes.centre-mersenne.org/item/10.5802/pmihes.28.pdf#page=16)

- Stefan Junk · [Comparison of partition functions in a space–time random environment](https://doi.org/10.1007/s10955-020-02566-4) · [Journal of Statistical Physics 181(1) (2020), 95–115](https://doi.org/10.1007/s10955-020-02566-4) · [arXiv 1811.03684v1](https://arxiv.org/pdf/1811.03684v1) · [Passage](https://doi.org/10.1007/s10955-020-02566-4)

- Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1) · [Passage](https://doi.org/10.1007/s00220-021-04259-9)

## Proof idea

Applying convex order to the identity function and its negative gives equality of the means. For each threshold, the excess above that threshold is a convex function, so its expectation is ordered as well. Conversely, first reduce to Lipschitz convex functions. Approximate such a function by piecewise linear convex functions with the same Lipschitz bound. Each approximation is an affine function plus a nonnegative linear combination of excesses above finitely many thresholds. Equality of the means and the inequalities for expected excesses give the comparison for each approximation. Subtract its value at zero. The common Lipschitz bound and the finite first moments then allow passage to the limit by dominated convergence.

## Lean implementation

The proof adapts the convex-order results of The Formal Papers Authors in Google DeepMind’s formal-papers library. The local proof relates Definition 11.4 to the criterion in terms of expected excesses.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/comparisons.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.convexOrder_iff_integral_posPart_le.json)
