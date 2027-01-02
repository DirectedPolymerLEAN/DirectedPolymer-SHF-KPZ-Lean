# Theorem 13.15 · Criterion for a positive collision tilt

[Numbered index](../numbers.html#n13.15) · [DP, Theorem 13.15]

Reader’s guide · Spatial covariance and meetings of two paths · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B1
#check DirectedPolymer.exists_positive_collision_tilt_iff
```

[Dependency map](../maps/DirectedPolymer.exists_positive_collision_tilt_iff.html) · [Text](../maps/DirectedPolymer.exists_positive_collision_tilt_iff.md) · [Data](../maps/DirectedPolymer.exists_positive_collision_tilt_iff.json)

## Mathematical statement

**Assumptions**

Allow any nonnegative variance parameter and nonnegative Green function, including infinite values.

For nonnegative σ(β)² and G, possibly infinite, there is an a > 0 with Tₐ G < 1 exactly when G is finite and σ(β)² G < 1.

## Comparison with the literature

**Related argument**

A positive tilt gives a positive reward, so an infinite collision sum rules out the tilted inequality even when the original variance is zero.

[Compare by topic](../comparisons.html#n13.15)

## Setting and notation

- G is the expected number of meetings at positive times for two independent reference walks started together. The variance of one normalized weight is σ(β)².
- B is the reciprocal of 1 − σ(β)² G in the strict second-moment regime.
- The tilted parameter Tₐ is (1 + σ(β)²) exp(a) − 1. The tilted bound Bₐ is the reciprocal of 1 − Tₐ G.

## Scope

- Finiteness of G is part of the criterion for tilting, including in the zero-variance case.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B1

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B1
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem exists_positive_collision_tilt_iff : (
∀ (χ G : ℝ≥0∞),
  (∃ a : ℝ, 0 < a ∧ ((1 + χ) * ENNReal.ofReal (Real.exp a) - 1) * G < 1) ↔
    G < ⊤ ∧ χ * G < 1
)
```

## Related results

- [Theorem 13.16 · Weighted exponential moments of the meeting count](../results/DirectedPolymer.normalizedPointToPlane_weighted_collision_exponential_moment_iSup.md) · Spatial covariance and meetings of two paths
- [Theorem 13.1 · Mixed second moment for unequal durations](../results/DirectedPolymer.normalizedPointToPlane_mixed_second_moment.md) · Spatial covariance and meetings of two paths
- [Theorem 13.2 · Spatial covariance decay uniform over both durations](../results/DirectedPolymer.normalizedPointToPlane_covariance_tendsto_zero_uniformly.md) · Spatial covariance and meetings of two paths
- [Theorem 13.3 · Expected full-path overlap of order 1/N for a polymer of length N](../results/DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds.md) · Spatial covariance and meetings of two paths

## Cite this result

[DP, Theorem 13.15] · `\cite[Theorem~13.15]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 13.15 in the bibliography](../bibliography.html?q=13.15)

- [Francis Comets, Quansheng Liu · §1.2, (4)–(5), (9), p. 314, and Remark 1.2, p. 316 (CL17)](../bibliography.html#CL17-sg)

This is an algebraic criterion. A positive tilt makes the factor multiplying G strictly positive, so an infinite G rules out the tilted inequality even at zero variance. In the application, G counts expected meetings at positive times and the variance is that of one normalized site weight. The separate passage to polymer probabilities also requires control of the random denominator.

**Two-walk background** · Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2)

Published version · §1.2, (4)–(5), (9), p. 314, and Remark 1.2, p. 316 · arXiv 1605.05108v2 · pp. 2–6 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (18)–(19) · The article and the earlier copy agree on the time convention. The initial meeting is counted in both.

The reference calculation averages the field for two independent reference walks. It does not by itself control probabilities under two normalized polymer laws, a maximum over durations or an infinite-volume polymer.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Comets and Liu**. Two walks and spatial covariance. Comets and Liu, journal, (4)–(5) and Proposition 2.1. Comparison from the recorded source review. Check the initial weight. Here meetings are counted strictly after the start. Unequal durations, spatial averaging and the tilted estimates require additional calculations.

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

## Proof idea

A positive tilt gives a strictly positive collision reward at least as large as the original reward. The strict inequality for the tilted reward thus forces a finite collision sum and the original strict inequality. Conversely, when the collision sum is zero any positive tilt works. For a positive finite collision sum, continuity from the right at zero gives the bound for small positive tilts.

## Lean implementation

The library extends its fixed-path averages, difference walk identities and renewal formulas.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/mixed.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.exists_positive_collision_tilt_iff.json)
