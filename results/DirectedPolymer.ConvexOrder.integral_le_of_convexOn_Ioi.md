# Theorem 11.7 · Convex order for functions convex on the positive half-line

[Numbered index](../numbers.html#n11.7) · [DP, Theorem 11.7]

Reader’s guide · Convex order and disorder phases · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.PolymerComparisons.A4
#check DirectedPolymer.ConvexOrder.integral_le_of_convexOn_Ioi
```

[Dependency map](../maps/DirectedPolymer.ConvexOrder.integral_le_of_convexOn_Ioi.html) · [Text](../maps/DirectedPolymer.ConvexOrder.integral_le_of_convexOn_Ioi.md) · [Data](../maps/DirectedPolymer.ConvexOrder.integral_le_of_convexOn_Ioi.json)

## Mathematical statement

**Assumptions**

The given laws are ordered in convex order and each variable is strictly positive almost surely. The function is convex on the open positive half-line and integrable for the larger law in convex order.

For laws supported on the strictly positive half-line, a function convex there and integrable for the larger law in convex order is also integrable for the smaller one. Its mean for the smaller law is at most its mean for the larger law.

## Comparison with the literature

**Related argument**

These are the convex order facts used in polymer comparisons. A convex function defined only on the positive half-line requires the stated support and integrability conditions.

[Compare by topic](../comparisons.html#n11.7)

## Setting and notation

- A smaller law in convex order has smaller or equal expectation for every admissible convex function. The two means agree.

## Scope

- Weak inequalities in convex order allow equality in distribution.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.PolymerComparisons.A4

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.PolymerComparisons.A4
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem ConvexOrder.integral_le_of_convexOn_Ioi : (
∀ (μ ν : Measure ℝ) (h : ConvexOrder μ ν)
  (hμ₀ : ∀ᵐ r ∂μ, 0 < r) (hν₀ : ∀ᵐ r ∂ν, 0 < r)
  (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Ioi 0) f) (hint : Integrable f ν),
  Integrable f μ ∧ (∫ r, f r ∂μ) ≤ ∫ r, f r ∂ν
)
```

## Related results

- [Theorem 11.6 · Conditional expectation decreases variability in convex order](../results/DirectedPolymer.convexOrder_condExp.md) · Convex order and disorder phases
- [Theorem 11.8 · Convex order and moments of order at least one](../results/DirectedPolymer.ConvexOrder.lintegral_rpow_le_of_nonneg.md) · Convex order and disorder phases
- [Theorem 11.1 · Convex order by excess above a threshold](../results/DirectedPolymer.convexOrder_iff_integral_posPart_le.md) · Convex order and disorder phases
- [Theorem 11.2 · Convex order of normalized partition functions as inverse temperature varies](../results/DirectedPolymer.convexOrder_of_inverseTemperature_le.md) · Convex order and disorder phases
- [Theorem 11.3 · Transfer of disorder phases by convex order](../results/DirectedPolymer.disorderPhases_of_convexOrder.md) · Convex order and disorder phases

## Cite this result

[DP, Theorem 11.7] · `\cite[Theorem~11.7]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 11.7 in the bibliography](../bibliography.html?q=11.7)

- [Hubert Lacoin · §5.2, (5.7)–(5.8), p. 15, and Lemmas 5.1–5.2, p. 16 (Lac26)](../bibliography.html#Lac26-sb)

Lacoin uses comparison by convex functions for polymer weights. These preliminary results concern general probability laws. A convex function on a half-line requires the support and integrability assumptions in the statement.

**Comparison** · Hubert Lacoin · [The localization transition for the directed polymer in a random environment is smooth](https://doi.org/10.5802/pmihes.28) · [Publications Mathématiques de l’IHÉS, online first (2026), 1–27](https://doi.org/10.5802/pmihes.28) · [Article text](https://pmihes.centre-mersenne.org/item/10.5802/pmihes.28.pdf#page=16) · [arXiv 2505.13382v2](https://arxiv.org/pdf/2505.13382v2)

Published version · §5.2, (5.7)–(5.8), p. 15, and Lemmas 5.1–5.2, p. 16 · arXiv 2505.13382v2 · §5.2, (30)–(31) and Lemmas 5.1–5.2, pp. 16–17 · The two equations were renumbered. The lemmas illustrate the use of this order for polymers.

The excess above each threshold characterizes convex order for integrable laws with equal means. The results here give related criteria and consequences for probability measures.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Lacoin · Junk (2020, 2022)**. Convex order and comparison of polymer laws. Lacoin, §5.2, (5.7)–(5.8), p. 15, and Lemmas 5.1–5.2, p. 16 · Junk (2020), Theorem 1 and Corollary 1, p. 99, and Corollary 2, p. 101 · Junk (2022), Theorem 1.1(i), p. 1089, and (8), p. 1091. Comparison from the recorded source review. Lacoin compares site weights. Junk compares walks by adding an independent walk. These are different ways to order partition functions. The criterion for an all-time maximum has separate hypotheses.

- Hubert Lacoin · [The localization transition for the directed polymer in a random environment is smooth](https://doi.org/10.5802/pmihes.28) · [Publications Mathématiques de l’IHÉS, online first (2026), 1–27](https://doi.org/10.5802/pmihes.28) · [arXiv 2505.13382v2](https://arxiv.org/pdf/2505.13382v2) · [Article text](https://pmihes.centre-mersenne.org/item/10.5802/pmihes.28.pdf) · [Passage](https://pmihes.centre-mersenne.org/item/10.5802/pmihes.28.pdf#page=16)

- Stefan Junk · [Comparison of partition functions in a space–time random environment](https://doi.org/10.1007/s10955-020-02566-4) · [Journal of Statistical Physics 181(1) (2020), 95–115](https://doi.org/10.1007/s10955-020-02566-4) · [arXiv 1811.03684v1](https://arxiv.org/pdf/1811.03684v1) · [Passage](https://doi.org/10.1007/s10955-020-02566-4)

- Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1) · [Passage](https://doi.org/10.1007/s00220-021-04259-9)

## Proof idea

Approximate the convex function from below on the positive half-line by an increasing sequence of finite maxima of affine minorants. Convex order compares the means of these maxima. Subtract the first approximation so that monotone convergence applies to nonnegative differences. Integrability under the larger law then gives integrability under the smaller law and the desired comparison.

## Lean implementation

The implementation combines Mathlib convexity with local partition function and conditional expectation arguments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/comparisons.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.ConvexOrder.integral_le_of_convexOn_Ioi.json)
