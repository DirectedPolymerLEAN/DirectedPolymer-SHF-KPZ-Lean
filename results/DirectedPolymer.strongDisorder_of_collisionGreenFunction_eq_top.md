# Theorem 10.1 · Recurrent collisions imply strong disorder for nonconstant disorder and admissible β ≠ 0

[Numbered index](../numbers.html#n10.1) · [DP, Theorem 10.1]

Reader’s guide · Collision and entropy criteria · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.RecurrentCollisions.A2
#check DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top
```

[Dependency map](../maps/DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top.html) · [Text](../maps/DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top.md) · [Data](../maps/DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top.json)

## Mathematical statement

**Assumptions**

The disorder is nonconstant, β is admissible and nonzero, and G is infinite.

For recurrent collisions, nonconstant ν and any admissible β ≠ 0, strong disorder holds from every starting site at time zero. The normalized partition function tends to zero almost surely.

### Compare statements and assumptions

- [Theorem 19.29 · Negative normalized free energy in strong disorder when σ(β)² G > 1](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_strongDisorder_of_one_lt_variance_mul_green.md)



## Comparison with the literature

**Different hypotheses or conclusions**

Theorem 2.9 of Junk and Lacoin concerns critical values. Here the assertion is at a fixed admissible nonzero parameter, which may also be negative.

[Compare by topic](../comparisons.html#n10.1)

## Setting and notation

- β₂ is the threshold for bounded second moments. β_c is the threshold for weak disorder. Their definitions concern nonnegative inverse temperatures. G is the expected number of meetings at positive times for two independent reference walks started together. The variance of one normalized weight is σ(β)².
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- A statement about a threshold is distinct from one at a specified inverse temperature.
- The fixed-temperature implication includes negative admissible β. No positive moment of the step length is imposed.
- The fixed-parameter, threshold and recurrence statements have distinct hypotheses.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.RecurrentCollisions.A2

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.RecurrentCollisions.A2
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem strongDisorder_of_collisionGreenFunction_eq_top : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (_hν : ¬ ∃ c : ℝ, ∀ᵐ r ∂ν, r = c) (_hβ : β ≠ 0)
  (_hG : referenceWalkCollisionGreenFunction p = ∞) (x : LatticeSite d),
  StrongDisorder p ν β hExp P ω x
)
```

## Related results

- [Theorem 10.7 · Collision criterion for vanishing critical inverse temperatures](../results/DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top.md) · Collision and entropy criteria
- [Theorem 10.8 · Affine dimension criterion for recurrent collisions with finite step variance](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_eq_top_iff_of_memLp.md) · Collision and entropy criteria
- [Theorem 10.2 · Entropy criterion for strong disorder](../results/DirectedPolymer.strongDisorder_of_incrementEntropy_lt_klDiv.md) · Collision and entropy criteria
- [Theorem 10.3 · Weak disorder up to the second-moment boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.md) · Collision and entropy criteria
- [Definition 10.5 · Laplace transform of the collision count](../results/DirectedPolymer.referenceWalkCollisionLocalTimeLaplaceTransform.md) · Collision and entropy criteria
- [Theorem 10.6 · Simultaneous vanishing of the two critical inverse temperatures](../results/DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero.md) · Collision and entropy criteria
- [Definition 3.13 · Strong disorder](../results/DirectedPolymer.StrongDisorder.md) · Martingales and disorder phases
- [Definition 4.6 · Collision Green function](../results/DirectedPolymer.referenceWalkCollisionGreenFunction.md) · Second moments and convergence

## Cite this result

[DP, Theorem 10.1] · `\cite[Theorem~10.1]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 10.1 in the bibliography](../bibliography.html?q=10.1)

- [Stefan Junk, Hubert Lacoin · Theorem 2.9 (JL26a)](../bibliography.html#JL26a-r2)

Junk and Lacoin, Theorem 2.9, compare two critical values. The library instead treats a fixed admissible nonzero parameter, including negative values. The proof uses the indicator of the event that a normalized weight exceeds one and estimates a fractional moment using a bounded statistic.

**Comparison** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

Theorem 2.9, p. 94, condition (9), p. 93, and §6, p. 109

For nonconstant disorder with a finite exponential moment at some positive parameter, Theorem 2.9 gives vanishing of the weak-disorder threshold when the second-moment threshold vanishes. The converse follows from the ordering of the two thresholds. The quantitative bound using a bounded statistic requires a separate argument.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Junk and Lacoin**. Recurrent collisions and the critical point. Junk and Lacoin, (9), p. 93, Theorem 2.9, p. 94, and §6, starting on p. 109. Comparison from the recorded source review. Theorem 2.9 assumes (9) and treats the implication between zero critical values. The fixed-temperature result and quantitative fractional moment bound use an additional argument with a bounded statistic.

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://doi.org/10.2140/om.2026.3.89)

## Proof idea

The fractional moment estimate uses the indicator that a normalized weight exceeds one to distinguish the original and size-biased laws. When the collision sum diverges, the expected square root of the partition function tends to zero. This bounds the mean of the partition function truncated at one from above, giving strong disorder.

## Lean implementation

The local calculation combines collision estimates, exponential bounds for bounded variables and the library’s phase criteria.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/phases-more.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top.json)
