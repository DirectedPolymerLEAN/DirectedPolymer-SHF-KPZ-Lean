# Theorem 13.9 · Averaging a weighted expectation over a pair of polymer paths

[Numbered index](../numbers.html#n13.9) · [DP, Theorem 13.9]

Reader’s guide · Spatial covariance and meetings of two paths · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A2
#check DirectedPolymer.normalizedPointToPlane_mul_polymerPairExpectation_lintegral
```

[Dependency map](../maps/DirectedPolymer.normalizedPointToPlane_mul_polymerPairExpectation_lintegral.html) · [Text](../maps/DirectedPolymer.normalizedPointToPlane_mul_polymerPairExpectation_lintegral.md) · [Data](../maps/DirectedPolymer.normalizedPointToPlane_mul_polymerPairExpectation_lintegral.json)

## Mathematical statement

**Assumptions**

Use the given walk law, an independent environment of common law ν and an admissible β. Fix the starting site unless the bound explicitly ranges over starts.

Multiply the polymer pair expectation of a nonnegative function of the paths by both normalized partition functions, then average over disorder. On the reference side, multiply the function by (1 + σ(β)²)^L before taking the expectation over the two independent walks. These expectations are equal. Both partition functions are almost surely finite.

## Comparison with the literature

**Related argument**

The two-walk calculation compares positions through their difference and averages over the common disorder at simultaneous visits.

[Compare by topic](../comparisons.html#n13.9)

## Setting and notation

- G is the expected number of meetings at positive times for two independent reference walks started together. The variance of one normalized weight is σ(β)².
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.
- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.
- The meeting probability at step k from x and y is written q_k(x,y). The second moment at duration k for a single start is b_k.
- L counts meetings of the two walks after time zero up to the shorter terminal time.

## Scope

- Count meetings L at positive elapsed times after the common start m, through the shorter duration. Infinite expectations are allowed.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A2

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A2
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedPointToPlane_mul_polymerPairExpectation_lintegral : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m n l : ℕ) (hmn : m ≤ n) (hml : m ≤ l) (x y : LatticeSite d)
  (f : PathIncrements d (n - m) → PathIncrements d (l - m) → ℝ≥0∞),
  let χ := normalizedDisorderWeightVariance ν β hExp
  let w := fun η => gibbsFactor β (fun j => ω j η)
  let W := fun η => normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η)
  let U : Ω → ℝ≥0∞ := fun η =>
    if hx : pointToPlanePartitionFunction p (w η) m n hmn x ≠ ∞ then
      if hy : pointToPlanePartitionFunction p (w η) m l hml y ≠ ∞ then
        polymerPairExpectation p (w η) m n l hmn hml x y hx hy f
      else 0
    else 0
  (∀ᵐ η ∂P, pointToPlanePartitionFunction p (w η) m n hmn x ≠ ∞ ∧
    pointToPlanePartitionFunction p (w η) m l hml y ≠ ∞) ∧
  AEMeasurable U P ∧
  (∫⁻ η, W η m n hmn x * W η m l hml y * U η ∂P) =
    ∑' a, ∑' b, referencePathProbability p a * referencePathProbability p b *
      f a b * (1 + χ) ^ pathCollisionLocalTimeFromSites x y a b
)
```

## Related results

- [Theorem 13.8 · Meeting probability via the transition law of the difference walk](../results/DirectedPolymer.referenceWalkCollisionProbabilityFromSites_identities_and_bound.md) · Spatial covariance and meetings of two paths
- [Theorem 13.1 · Mixed second moment for unequal durations](../results/DirectedPolymer.normalizedPointToPlane_mixed_second_moment.md) · Spatial covariance and meetings of two paths
- [Theorem 13.2 · Spatial covariance decay uniform over both durations](../results/DirectedPolymer.normalizedPointToPlane_covariance_tendsto_zero_uniformly.md) · Spatial covariance and meetings of two paths
- [Theorem 13.3 · Expected full-path overlap of order 1/N for a polymer of length N](../results/DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds.md) · Spatial covariance and meetings of two paths

## Cite this result

[DP, Theorem 13.9] · `\cite[Theorem~13.9]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 13.9 in the bibliography](../bibliography.html?q=13.9)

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

Multiplying by the two partition functions cancels the two path normalizations. Integrate the remaining nonnegative path weights over the disorder. A site visited by just one walk contributes mean one. Each common arrival contributes the second moment of one normalized weight.

## Lean implementation

The library extends its fixed-path averages, difference walk identities and renewal formulas.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/mixed.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedPointToPlane_mul_polymerPairExpectation_lintegral.json)
