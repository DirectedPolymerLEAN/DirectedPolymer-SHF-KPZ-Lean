# Theorem 13.19 · Lower bound on the expected full-path overlap

[Numbered index](../numbers.html#n13.19) · [DP, Theorem 13.19]

Reader’s guide · Spatial covariance and meetings of two paths · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B5
#check DirectedPolymer.expected_full_path_overlap_ge_of_finite_second_moment
```

[Dependency map](../maps/DirectedPolymer.expected_full_path_overlap_ge_of_finite_second_moment.html) · [Text](../maps/DirectedPolymer.expected_full_path_overlap_ge_of_finite_second_moment.md) · [Data](../maps/DirectedPolymer.expected_full_path_overlap_ge_of_finite_second_moment.json)

## Mathematical statement

**Assumptions**

Use the given walk law, an independent environment of common law ν and an admissible β. Fix the starting site unless the bound explicitly ranges over starts.

If σ(β)² is finite, W has a finite positive second moment b_N for each N ≥ 1. The sum of q_k(0,0) over 1 ≤ k ≤ N, divided by N b_N, is a lower bound for E[R_N].

## Comparison with the literature

**Deduction**

Apply Cauchy–Schwarz to the weighted visit probability at each site before summing over sites and times.

[Compare by topic](../comparisons.html#n13.19)

## Setting and notation

- G is the expected number of meetings at positive times for two independent reference walks started together. The variance of one normalized weight is σ(β)².
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.
- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.
- For two independent paths under the polymer law in the same environment, R_(N,k) is the probability of a meeting at time k with terminal time N. It is the sum of squared visit probabilities. R_N is its average over times 1 through N.
- The meeting probability at step k from x and y is written q_k(x,y). The second moment at duration k for a single start is b_k.
- B is the reciprocal of 1 − σ(β)² G in the strict second-moment regime.
- The conditional exponential moment of the count of meetings through time N with parameter a is denoted by U_N(a).

## Scope

- Two polymer paths are conditionally independent in the same environment. Their meeting count starts after time zero.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B5

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B5
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem expected_full_path_overlap_ge_of_finite_second_moment : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (N : ℕ+),
  let W : ℕ → Ω → ℝ≥0∞ := fun n η =>
    normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η) 0 n (Nat.zero_le _) x
  let w := fun η => gibbsFactor β (fun j => ω j η)
  let R : Ω → ℝ := fun η =>
    if hf : pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞ then
      expectedIntervalOverlap p (w η) 0 N (Nat.zero_le _) x hf 1 N
        (Nat.zero_le _) N.property le_rfl
    else 0
  let χ := normalizedDisorderWeightVariance ν β hExp
  let b := ∫ η, (W N η).toReal ^ 2 ∂P
  let GN := ∑ k ∈ Finset.Icc 1 (N : ℕ), (referenceWalkCollisionProbability p k).toReal
  χ < ⊤ →
  (∀ᵐ η ∂P, 0 < W N η ∧ W N η < ⊤ ∧
    pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞) ∧
  Integrable R P ∧ Integrable (fun η => (W N η).toReal ^ 2) P ∧ 0 < b ∧
  GN / ((N : ℝ) * b) ≤ ∫ η, R η ∂P
)
```

## Related results

- [Theorem 13.3 · Expected full-path overlap of order 1/N for a polymer of length N](../results/DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds.md) · Spatial covariance and meetings of two paths
- [Theorem 13.18 · Mean overlap bound from a logarithmic moment](../results/DirectedPolymer.expected_full_path_overlap_le_of_log_moment.md) · Spatial covariance and meetings of two paths
- [Theorem 13.23 · Uniform exponential moments of the meeting count and its conditional mean](../results/DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap.md) · Spatial covariance and meetings of two paths
- [Theorem 13.24 · Logarithmic bound on the conditional mean meeting count over all durations](../results/DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le.md) · Spatial covariance and meetings of two paths
- [Theorem 13.20 · Exponential collision and overlap bounds for Gaussian disorder](../results/DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian.md) · Spatial covariance and meetings of two paths
- [Theorem 13.1 · Mixed second moment for unequal durations](../results/DirectedPolymer.normalizedPointToPlane_mixed_second_moment.md) · Spatial covariance and meetings of two paths
- [Theorem 13.2 · Spatial covariance decay uniform over both durations](../results/DirectedPolymer.normalizedPointToPlane_covariance_tendsto_zero_uniformly.md) · Spatial covariance and meetings of two paths

## Cite this result

[DP, Theorem 13.19] · `\cite[Theorem~13.19]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 13.19 in the bibliography](../bibliography.html?q=13.19)

- [Francis Comets, Quansheng Liu · §1.2, (4)–(5), (9), p. 314, and Remark 1.2, p. 316 (CL17)](../bibliography.html#CL17-sg)

Apply Cauchy–Schwarz to each weighted visit probability before summing. The reference collision count comes from the two-walk calculation. The lower bound concerns the expectation over the disorder of the normalized full-path overlap.

**Two-walk background** · Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2)

Published version · §1.2, (4)–(5), (9), p. 314, and Remark 1.2, p. 316 · arXiv 1605.05108v2 · pp. 2–6 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (18)–(19) · The article and the earlier copy agree on the time convention. The initial meeting is counted in both.

The reference calculation averages the field for two independent reference walks. It does not by itself control probabilities under two normalized polymer laws, a maximum over durations or an infinite-volume polymer.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Comets and Liu**. Two walks and spatial covariance. Comets and Liu, journal, (4)–(5) and Proposition 2.1. Comparison from the recorded source review. Check the initial weight. Here meetings are counted strictly after the start. Unequal durations, spatial averaging and the tilted estimates require additional calculations.

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

## Proof idea

Multiply each polymer visit probability by the normalized partition function. Its disorder mean is then the reference walk probability of the visit. Cauchy–Schwarz bounds the square of this mean by the second moment of the partition function times the mean squared polymer visit probability. Summing over sites gives the reference meeting probability on the left. Sum over times and divide by the duration and the second moment.

## Lean implementation

The library extends its fixed-path averages, difference walk identities and renewal formulas.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/mixed.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.expected_full_path_overlap_ge_of_finite_second_moment.json)
