# Theorem 13.2 · Spatial covariance decay uniform over both durations

[Numbered index](../numbers.html#n13.2) · [DP, Theorem 13.2]

Reader’s guide · Spatial covariance and meetings of two paths · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A6
#check DirectedPolymer.normalizedPointToPlane_covariance_tendsto_zero_uniformly
```

[Dependency map](../maps/DirectedPolymer.normalizedPointToPlane_covariance_tendsto_zero_uniformly.html) · [Text](../maps/DirectedPolymer.normalizedPointToPlane_covariance_tendsto_zero_uniformly.md) · [Data](../maps/DirectedPolymer.normalizedPointToPlane_covariance_tendsto_zero_uniformly.json)

## Mathematical statement

**Assumptions**

Assume σ(β)² G < 1 at admissible β. The walk and disorder laws remain fixed.

If σ(β)² G < 1, the covariance tends to zero as the distance between the starting sites tends to infinity. For fixed step law, disorder law and β, the distance required for a given accuracy works for every common starting time, both durations and every probability space carrying the prescribed independent disorder.

## Comparison with the literature

**Uniformity**

The spatial covariance formula of Comets and Liu concerns the limits. Here one distance bound works for both finite durations simultaneously, with the laws and inverse temperature fixed.

[Comets and Liu (2017) · Proposition 2.1](https://doi.org/10.1016/j.jmaa.2017.05.043)

Comets and Liu give the spatial formula for the limits in a simple walk model. Under the strict collision condition here one distance bound at a given accuracy works simultaneously for both finite durations and every common starting time, with the laws and inverse temperature fixed.

[Compare by topic](../comparisons.html#n13.2)

## Setting and notation

- G is the expected number of meetings at positive times for two independent reference walks started together. The variance of one normalized weight is σ(β)².
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.
- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.
- The meeting probability at step k from x and y is written q_k(x,y). The second moment at duration k for a single start is b_k.
- B is the reciprocal of 1 − σ(β)² G in the strict second-moment regime.

## Scope

- The starting time is common to the two polymers. A mixed moment is the expectation of the product. Subtract one for the covariance of two mean-one variables.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A6

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A6
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedPointToPlane_covariance_tendsto_zero_uniformly : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν),
  let χ := normalizedDisorderWeightVariance ν β hExp
  let G := referenceWalkCollisionGreenFunction p
  χ * G < 1 → ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
  ∀ {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x y : LatticeSite d),
  let W : LatticeSite d → ℕ → Ω → ℝ≥0∞ := fun z k η =>
    normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m (m + k) (Nat.le_add_right m k) z
  let C : ℕ → ℕ → ℝ := fun n l =>
    cov[fun η => (W x n η).toReal, fun η => (W y l η).toReal; P]
  R ≤ ‖x - y‖ → ∀ n l, |C n l| < ε
)
```

## Related results

- [Theorem 13.1 · Mixed second moment for unequal durations](../results/DirectedPolymer.normalizedPointToPlane_mixed_second_moment.md) · Spatial covariance and meetings of two paths
- [Theorem 13.11 · Limiting spatial covariance and a finite-time error bound](../results/DirectedPolymer.normalizedPointToPlane_covariance_limit_and_error.md) · Spatial covariance and meetings of two paths
- [Theorem 13.13 · Renewal representation of the second moment](../results/DirectedPolymer.normalizedPointToPlane_second_moments_eq_renewal_sums.md) · Spatial covariance and meetings of two paths
- [Theorem 13.14 · Transition-averaged mixed second moments and covariance](../results/DirectedPolymer.normalizedPointToPlane_transition_averaged_mixed_second_moment_and_covariance.md) · Spatial covariance and meetings of two paths
- [Theorem 13.12 · Mixed second moment for two starting distributions](../results/DirectedPolymer.normalizedPointToPlane_averaged_mixed_second_moment.md) · Spatial covariance and meetings of two paths
- [Theorem 13.3 · Expected full-path overlap of order 1/N for a polymer of length N](../results/DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds.md) · Spatial covariance and meetings of two paths

## Cite this result

[DP, Theorem 13.2] · `\cite[Theorem~13.2]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

### Citing the comparison

We use spatial covariance decay uniform in both durations under the strict second-moment condition [DP, Theorem 13.2]. Compare the covariance of the limits in Comets and Liu (2017, Proposition 2.1).

~~~tex
We use spatial covariance decay uniform in both durations under the strict second-moment condition~\cite[Theorem~13.2]{DirectedPolymer010}. Compare the covariance of the limits in Comets and Liu~\cite[Proposition 2.1]{CometsLiu2017}.
~~~

[Paper and library BibTeX](../citations/theorem-13.2.bib)

## Mathematical sources

[Find Theorem 13.2 in the bibliography](../bibliography.html?q=13.2)

- [Francis Comets, Quansheng Liu · Proposition 2.1, equations (17)–(19) (CL17)](../bibliography.html#CL17-r2)

Compare the spatial covariance of the limits in Comets and Liu. Their convention includes an initial weight. The estimates here separate a finite-duration error from decay with the distance between starts. The latter is uniform over both durations.

**Spatial comparison** · Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2)

Published version · §1.2, (4)–(5), (9), p. 314, Remark 1.2, p. 316, and §2.1, Proposition 2.1, (17), p. 317 · arXiv 1605.05108v2 · pp. 2–6 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (18)–(19) · For covariance compare (17) in both versions. Equations (18)–(19) concern the mean squared error.

Their spatial formula concerns the limiting covariance for simple symmetric walk under the assumptions of Proposition 2.1. At distinct starting sites the two independent initial weights have mean one. At the same site the common weight changes the second moment. Unequal durations and uniform error estimates require further steps.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Comets and Liu**. Two walks and spatial covariance. Comets and Liu, journal, (4)–(5) and Proposition 2.1. Comparison from the recorded source review. Check the initial weight. Here meetings are counted strictly after the start. Unequal durations, spatial averaging and the tilted estimates require additional calculations.

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

## Proof idea

For each fixed positive time the meeting probability tends to zero as the starting sites separate, since it is a point mass of the difference walk. After multiplication by the weight variance, the equal-start terms give a summable bound. Dominated convergence and the common covariance upper bound make the estimate uniform in both durations.

## Lean implementation

The library extends its fixed-path averages, difference walk identities and renewal formulas.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/mixed.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedPointToPlane_covariance_tendsto_zero_uniformly.json)
