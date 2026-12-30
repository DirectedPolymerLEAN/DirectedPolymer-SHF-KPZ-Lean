# Theorem 13.1 · Mixed second moment for unequal durations

[Numbered index](../numbers.html#n13.1) · [DP, Theorem 13.1]

Reader’s guide · Spatial covariance and meetings of two paths · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A3
#check DirectedPolymer.normalizedPointToPlane_mixed_second_moment
```

[Dependency map](../maps/DirectedPolymer.normalizedPointToPlane_mixed_second_moment.html) · [Text](../maps/DirectedPolymer.normalizedPointToPlane_mixed_second_moment.md) · [Data](../maps/DirectedPolymer.normalizedPointToPlane_mixed_second_moment.json)

## Mathematical statement

**Assumptions**

Use the given walk law, an independent environment of common law ν and an admissible β. Fix the starting site unless the bound explicitly ranges over starts.

For two starts x and y at the same time, let h be the shorter duration. The expectation of the product of the normalized partition functions is one plus σ(β)² times the sum of q_k(x,y) b_(h−k) over 1 ≤ k ≤ h. This identity holds even for infinite σ(β)², with zero times infinity interpreted as zero.

## Comparison with the literature

**Different setting**

Comets and Liu compare spatial covariances for simple walk. Here the paths may have different durations. Only positive times common to both enter the meeting sum.

[Comets and Liu (2017) · Section 1.2 and Proposition 2.1](https://doi.org/10.1016/j.jmaa.2017.05.043)

The simple walk comparison includes the initial weight. Here the starts may differ at one common time and the durations may be unequal. Only common positive arrival times contribute. The formula allows infinite variance with the stated convention for a zero factor.

[Compare by topic](../comparisons.html#n13.1)

## Setting and notation

- G is the expected number of meetings at positive times for two independent reference walks started together. The variance of one normalized weight is σ(β)².
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.
- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.
- The meeting probability at step k from x and y is written q_k(x,y). The second moment at duration k for a single start is b_k.
- L counts meetings of the two walks after time zero up to the shorter terminal time.

## Scope

- The mixed moment is a nonnegative extended integral. To identify a real covariance by subtracting one, first check that the product is integrable.
- The walk time k is elapsed time from the common start m, which need not be zero.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A3

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A3
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedPointToPlane_mixed_second_moment : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x y : LatticeSite d),
  let W : LatticeSite d → ℕ → Ω → ℝ≥0∞ := fun z k η =>
    normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m (m + k) (Nat.le_add_right m k) z
  let χ := normalizedDisorderWeightVariance ν β hExp
  let b : ℕ → ℝ≥0∞ := fun j => ∫⁻ η, (W 0 j η) ^ 2 ∂P
  ∀ n l : ℕ, let h := min n l
    (∫⁻ η, W x n η * W y l η ∂P) =
      1 + χ * ∑ k ∈ Finset.Icc 1 h,
        referenceWalkCollisionProbabilityFromSites p x y k * b (h - k)
)
```

## Related results

- [Theorem 13.11 · Limiting spatial covariance and a finite-time error bound](../results/DirectedPolymer.normalizedPointToPlane_covariance_limit_and_error.md) · Spatial covariance and meetings of two paths
- [Theorem 13.2 · Spatial covariance decay uniform over both durations](../results/DirectedPolymer.normalizedPointToPlane_covariance_tendsto_zero_uniformly.md) · Spatial covariance and meetings of two paths
- [Theorem 13.13 · Renewal representation of the second moment](../results/DirectedPolymer.normalizedPointToPlane_second_moments_eq_renewal_sums.md) · Spatial covariance and meetings of two paths
- [Theorem 13.14 · Transition-averaged mixed second moments and covariance](../results/DirectedPolymer.normalizedPointToPlane_transition_averaged_mixed_second_moment_and_covariance.md) · Spatial covariance and meetings of two paths
- [Theorem 13.9 · Averaging a weighted expectation over a pair of polymer paths](../results/DirectedPolymer.normalizedPointToPlane_mul_polymerPairExpectation_lintegral.md) · Spatial covariance and meetings of two paths
- [Theorem 13.10 · Spatial covariance of normalized partition functions at finite durations](../results/DirectedPolymer.normalizedPointToPlane_covariance.md) · Spatial covariance and meetings of two paths
- [Definition 1.3 · Normalized partition function with a free endpoint](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · Paths and partition functions
- [Theorem 13.3 · Expected full-path overlap of order 1/N for a polymer of length N](../results/DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds.md) · Spatial covariance and meetings of two paths

## Cite this result

[DP, Theorem 13.1] · `\cite[Theorem~13.1]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

### Citing the comparison

For the mixed second moment with unequal durations and a common initial time we use [DP, Theorem 13.1]. Compare the two-walk calculation in Comets and Liu (2017, Section 1.2 and Proposition 2.1).

~~~tex
For the mixed second moment with unequal durations and a common initial time we use~\cite[Theorem~13.1]{DirectedPolymer010}. Compare the two-walk calculation in Comets and Liu~\cite[Section 1.2 and Proposition 2.1]{CometsLiu2017}.
~~~

[Paper and library BibTeX](../citations/theorem-13.1.bib)

## Mathematical sources

[Find Theorem 13.1 in the bibliography](../bibliography.html?q=13.1)

- [Francis Comets, Quansheng Liu · §1.2, (4)–(5), (9), p. 314, Remark 1.2, p. 316, and §2.1, Proposition 2.1, (17), p. 317 (CL17)](../bibliography.html#CL17-se)

Comets and Liu give the two-walk calculation for simple walk. Here the walks can start at different sites at the same time and end after different durations. Count meetings only on their common positive times.

**Spatial comparison** · Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2)

Published version · §1.2, (4)–(5), (9), p. 314, Remark 1.2, p. 316, and §2.1, Proposition 2.1, (17), p. 317 · arXiv 1605.05108v2 · pp. 2–6 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (18)–(19) · For covariance compare (17) in both versions. Equations (18)–(19) concern the mean squared error.

Their spatial formula concerns the limiting covariance for simple symmetric walk under the assumptions of Proposition 2.1. At distinct starting sites the two independent initial weights have mean one. At the same site the common weight changes the second moment. Unequal durations and uniform error estimates require further steps.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Comets and Liu**. Two walks and spatial covariance. Comets and Liu, journal, (4)–(5) and Proposition 2.1. Comparison from the recorded source review. Check the initial weight. Here meetings are counted strictly after the start. Unequal durations, spatial averaging and the tilted estimates require additional calculations.

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

## Proof idea

Average the product of the two path weights over the environment. Expand the resulting product over subsets of meeting times up to the shorter duration. Group nonempty subsets by their first selected meeting. The walks may have met earlier. After the selected meeting the remaining factor is the second moment for equal starts.

## Lean implementation

The library extends its fixed-path averages, difference walk identities and renewal formulas.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/mixed.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedPointToPlane_mixed_second_moment.json)
