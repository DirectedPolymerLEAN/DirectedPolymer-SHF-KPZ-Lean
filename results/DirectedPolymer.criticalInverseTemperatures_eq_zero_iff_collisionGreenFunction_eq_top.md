# Theorem 10.7 · Collision criterion for vanishing critical inverse temperatures

[Numbered index](../numbers.html#n10.7) · [DP, Theorem 10.7]

Reader’s guide · Collision and entropy criteria · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.RecurrentCollisions.A4
#check DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top
```

[Dependency map](../maps/DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top.html) · [Text](../maps/DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top.md) · [Data](../maps/DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top.json)

## Mathematical statement

**Assumptions**

Assume nonconstant disorder and existence of at least one admissible strictly positive inverse temperature.

Suppose ν is nonconstant and some positive β is admissible. Then β₂ = 0 exactly when collisions are recurrent. The same equivalence holds for β_c = 0.

## Comparison with the literature

**Deduction**

The threshold implication in Junk and Lacoin combines with the order of the thresholds. The equivalence with recurrence has additional assumptions on the disorder.

[Compare by topic](../comparisons.html#n10.7)

## Setting and notation

- β₂ is the threshold for bounded second moments. β_c is the threshold for weak disorder. Their definitions concern nonnegative inverse temperatures. G is the expected number of meetings at positive times for two independent reference walks started together. The variance of one normalized weight is σ(β)².
- The inverse temperature is restricted to the nonnegative branch in the definition of the critical parameters.

## Scope

- A statement about a threshold is distinct from one at a specified inverse temperature.
- The fixed-parameter, threshold and recurrence statements have distinct hypotheses.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.RecurrentCollisions.A4

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.RecurrentCollisions.A4
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (_hν : ¬ ∃ c : ℝ, ∀ᵐ r ∂ν, r = c)
  (a : ℝ) (_ha : 0 < a) (_hExpA : Integrable (fun r : ℝ => Real.exp (a * r)) ν),
  (l2CriticalInverseTemperature p ν = 0 ↔ referenceWalkCollisionGreenFunction p = ∞) ∧
  (criticalInverseTemperature p ν = 0 ↔ referenceWalkCollisionGreenFunction p = ∞)
)
```

## Related results

- [Theorem 10.1 · Recurrent collisions imply strong disorder for nonconstant disorder and admissible β ≠ 0](../results/DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top.md) · Collision and entropy criteria
- [Theorem 10.8 · Affine dimension criterion for recurrent collisions with finite step variance](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_eq_top_iff_of_memLp.md) · Collision and entropy criteria
- [Theorem 10.2 · Entropy criterion for strong disorder](../results/DirectedPolymer.strongDisorder_of_incrementEntropy_lt_klDiv.md) · Collision and entropy criteria
- [Theorem 10.3 · Weak disorder up to the second-moment boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.md) · Collision and entropy criteria
- [Theorem 10.6 · Simultaneous vanishing of the two critical inverse temperatures](../results/DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero.md) · Collision and entropy criteria
- [Definition 5.34 · Critical inverse temperature for bounded second moments](../results/DirectedPolymer.l2CriticalInverseTemperature.md) · Free energy and critical points
- [Definition 3.4 · Critical inverse temperature for weak disorder](../results/DirectedPolymer.criticalInverseTemperature.md) · Martingales and disorder phases

## Cite this result

[DP, Theorem 10.7] · `\cite[Theorem~10.7]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 10.7 in the bibliography](../bibliography.html?q=10.7)

- [Francis Comets, Nobuo Yoshida · Theorem 1.1 (CY06)](../bibliography.html#thm-1-1)
- [Francis Comets, Nobuo Yoshida · Theorem 3.2 (CY06)](../bibliography.html#thm-3-2)
- [Stefan Junk, Hubert Lacoin · Theorem 2.9 (JL26a)](../bibliography.html#JL26a-r2)

Junk and Lacoin, Theorem 2.9, prove one implication under (9). The reverse follows from the order of the two thresholds. If no positive parameter is admissible, both thresholds are zero by definition. Equivalence with recurrence additionally needs nonconstant disorder and a positive admissible parameter.

**Comparison** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

Theorem 2.9, p. 94, condition (9), p. 93, and §6, p. 109

For nonconstant disorder with a finite exponential moment at some positive parameter, Theorem 2.9 gives vanishing of the weak-disorder threshold when the second-moment threshold vanishes. The converse follows from the ordering of the two thresholds. The quantitative bound using a bounded statistic requires a separate argument.

**Part of the low-dimensional argument** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · The Annals of Probability 34(5) (2006), 1746–1770

Theorem 1.1, p. 1749, Theorem 3.2(a), pp. 1753–1754, and the credit on p. 1755

For simple symmetric walk with nonconstant disorder and finite exponential moments of all real orders, the critical inverse temperature vanishes in dimensions one and two. Theorem 10.7 relates the vanishing of both thresholds to divergence of the collision sum. Apply Theorems 2.13 and 10.8 for simple symmetric walk. Comets and Yoshida credit Comets, Shiga and Yoshida, Theorem 1.3(b).

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Junk and Lacoin**. Recurrent collisions and the critical point. Junk and Lacoin, (9), p. 93, Theorem 2.9, p. 94, and §6, starting on p. 109. Comparison from the recorded source review. Theorem 2.9 assumes (9) and treats the implication between zero critical values. The fixed-temperature result and quantitative fractional moment bound use an additional argument with a bounded statistic.

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://doi.org/10.2140/om.2026.3.89)

## Proof idea

Under the stated assumptions the second-moment threshold is positive exactly when the collision sum is finite. Take the complementary cases and use the equivalence of vanishing of the two thresholds.

## Lean implementation

The local calculation combines collision estimates, exponential bounds for bounded variables and the library’s phase criteria.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/phases-more.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top.json)
