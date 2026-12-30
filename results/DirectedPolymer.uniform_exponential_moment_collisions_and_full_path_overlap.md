# Theorem 13.23 · Uniform exponential moments of the meeting count and its conditional mean

[Numbered index](../numbers.html#n13.23) · [DP, Theorem 13.23]

Reader’s guide · Spatial covariance and meetings of two paths · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.NegativeMomentsAndCollisions.C1
#check DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap
```

[Dependency map](../maps/DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap.html) · [Text](../maps/DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap.md) · [Data](../maps/DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap.json)

## Mathematical statement

Assume G < ∞ and σ(β)² G < 1. Fix the law of the walk, the disorder law and the admissible inverse temperature. Assume that a normalized site weight has a finite negative moment. There is a positive exponent and a common finite upper bound on the expectations over the disorder of the conditional exponential moment of the collision count and of the exponential of its conditional mean. These constants work at every positive duration and every deterministic starting site.

## Comparison with the literature

**Deduction**

The same constants work for each duration and each fixed starting site. This estimate controls expectations at a given duration, before taking any supremum.

[Compare by topic](../comparisons.html#n13.23)

## Setting and notation

- G is the expected number of meetings at positive times for two independent reference walks started together. The variance of one normalized weight is σ(β)².
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.
- For two independent paths under the polymer law in the same environment, R_(N,k) is the probability of a meeting at time k with terminal time N. It is the sum of squared visit probabilities. R_N is its average over times 1 through N.

## Scope

- The law of the environment and the increment law are fixed. The exponential bounds concern positive terminal times.
- The expectation over paths given the environment is taken before the disorder probability or moment.
- This combines the negative moment criterion and a collision estimate. The common exponential bound needs both inputs.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.NegativeMomentsAndCollisions.C1

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.NegativeMomentsAndCollisions.C1
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem uniform_exponential_moment_collisions_and_full_path_overlap : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  (q : ℝ) (hq : 0 < q)
  (hNeg : Integrable (fun y => (normalizedDisorderWeight ν β hExp y).val ^ (-q)) ν)
  (hGreen : referenceWalkCollisionGreenFunction p < ∞)
  (hSmall : normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p < 1),
  ∃ b K : ℝ, 0 < b ∧ 0 < K ∧ ∀
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d) (N : ℕ+),
    let w := fun η => gibbsFactor β (fun j => ω j η)
    let R := fun η =>
      if hf : pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞ then
        expectedIntervalOverlap p (w η) 0 N (Nat.zero_le _) x hf 1 N
          (Nat.zero_le _) N.property le_rfl
      else 0
    let U := fun η =>
      if hf : pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞ then
        polymerPairExpectation p (w η) 0 N N (Nat.zero_le _) (Nat.zero_le _) x x hf hf
          (fun π π' => ENNReal.ofReal (Real.exp (b * (pathCollisionLocalTime N π π' : ℝ))))
      else 0
    (∀ᵐ η ∂P, pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞ ∧ U η ≠ ∞) ∧
    Integrable (fun η => (U η).toReal) P ∧
    Integrable (fun η => Real.exp (b * (N : ℝ) * R η)) P ∧
    (∫ η, Real.exp (b * (N : ℝ) * R η) ∂P) ≤ (∫ η, (U η).toReal ∂P) ∧
    (∫ η, (U η).toReal ∂P) ≤ K
)
```

## Related results

- [Theorem 16.14 · Almost sure convergence to the infinite-volume conditional mean meeting count](../results/DirectedPolymer.ae_tendsto_expected_collision_count_infiniteVolume.md) · Infinite-volume polymer measures
- [Theorem 16.19 · Almost sure convergence of visit probabilities in ℓ² over times and sites](../results/DirectedPolymer.ae_tendsto_polymerVisitProbability_sum_squared_error_zero.md) · Infinite-volume polymer measures
- [Theorem 13.25 · Almost sure convergence of the conditional mean meeting count](../results/DirectedPolymer.ae_tendsto_expected_collision_count_of_variance_mul_green_lt_one.md) · Spatial covariance and meetings of two paths
- [Theorem 13.26 · Almost sure boundedness of the conditional mean meeting counts](../results/DirectedPolymer.ae_iSup_expected_collision_count_lt_top_of_variance_mul_green_lt_one.md) · Spatial covariance and meetings of two paths
- [Theorem 13.27 · Exponential tail of the maximal conditional mean meeting count](../results/DirectedPolymer.measure_iSup_expected_collision_count_ge_le.md) · Spatial covariance and meetings of two paths
- [Theorem 13.3 · Expected full-path overlap of order 1/N for a polymer of length N](../results/DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds.md) · Spatial covariance and meetings of two paths
- [Theorem 13.24 · Logarithmic bound on the conditional mean meeting count over all durations](../results/DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le.md) · Spatial covariance and meetings of two paths
- [Theorem 13.1 · Mixed second moment for unequal durations](../results/DirectedPolymer.normalizedPointToPlane_mixed_second_moment.md) · Spatial covariance and meetings of two paths

## Cite this result

[DP, Theorem 13.23] · `\cite[Theorem~13.23]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 13.23 in the bibliography](../bibliography.html?q=13.23)

- [Francis Comets, Quansheng Liu · §1.2, (4)–(5), (9), p. 314, and Remark 1.2, p. 316 (CL17)](../bibliography.html#CL17-sg)
- [Ryoki Fukushima, Stefan Junk · (1.1), p. 1, Condition 1, (2.1), Theorem 2.1 and Remark 2.3, p. 2, and Lemma 3.1(i), p. 3 (FJ23)](../bibliography.html#FJ23-sa)
- [Stefan Junk · Theorem 1.1(iii), (6), p. 1090, Theorem 2.1(iv), (8), (13)–(14), pp. 1091–1092, and proof p. 1095 (Jun22)](../bibliography.html#Jun22-se)

The collision estimate is combined with control of a lower tail. Passing from an exponential moment at a fixed horizon to a simultaneous bound over horizons is a separate step.

**Negative moment comparison** · Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · Published text · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1)

Published version · Theorem 1.1(iii), (6), p. 1090, Theorem 2.1(iv), (8), (13)–(14), pp. 1091–1092, and proof p. 1095 · arXiv 2105.03107v1 · Theorem 1.1(ii), (6), p. 3, Theorem 2.1(iv), (8), (13)–(14), p. 4, and proof p. 6 · The negative moment implication moves from (ii) to (iii) in Theorem 1.1. The martingale version remains Theorem 2.1(iv).

Junk treats negative moments of the normalized partition function. The library also uses a strict second moment condition and a weighted two-walk estimate to control exponential moments of collisions. The bound holds for each starting site and positive duration with the same constants.

**Negative tail comparison** · Ryoki Fukushima, Stefan Junk · [Moment characterization of the weak disorder phase for directed polymers in a class of unbounded environments](https://doi.org/10.1214/23-ecp545) · [Electronic Communications in Probability 28 (2023), paper 41, 1–9](https://doi.org/10.1214/23-ecp545) · Published text · [arXiv 2303.01918v1](https://arxiv.org/pdf/2303.01918v1)

Published version · (1.1), p. 1, Condition 1, (2.1), Theorem 2.1 and Remark 2.3, p. 2, and Lemma 3.1(i), p. 3 · arXiv 2303.01918v1 · (1.1), p. 1, Condition 1, (2.1), Theorem 2.1 and Remark 2.3, p. 2 · In (2.1) the journal uses twice the inverse temperature in both exponents. The preprint uses the inverse temperature itself. Remark 2.3 remains a suggestion about the negative tail.

The remark provides context for controlling small denominators. The collision estimate also requires the strict second moment condition. Uniform bounds at each horizon and each deterministic start concern a different quantity from a negative moment.

**Two-walk background** · Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2)

Published version · §1.2, (4)–(5), (9), p. 314, and Remark 1.2, p. 316 · arXiv 1605.05108v2 · pp. 2–6 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (18)–(19) · The article and the earlier copy agree on the time convention. The initial meeting is counted in both.

The reference calculation averages the field for two independent reference walks. It does not by itself control probabilities under two normalized polymer laws, a maximum over durations or an infinite-volume polymer.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Junk · Fukushima and Junk · Comets and Liu**. Negative moments and collisions. Junk, Theorem 1.1(iii), p. 1090, and Theorem 2.1(iv), pp. 1091–1092 · Fukushima and Junk, Condition 1 and Remark 2.3, p. 2 · Comets and Liu, Proposition 2.1. Comparison from the recorded source review. Junk assumes disorder bounded below. Fukushima and Junk suggest an analogous condition on the negative tail. Here a single finite negative moment of the normalized weight suffices for the weak disorder criterion. The collision bounds have additional hypotheses.

- Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1) · [Passage](https://doi.org/10.1007/s00220-021-04259-9)

- Ryoki Fukushima, Stefan Junk · [Moment characterization of the weak disorder phase for directed polymers in a class of unbounded environments](https://doi.org/10.1214/23-ecp545) · [Electronic Communications in Probability 28 (2023), paper 41, 1–9](https://doi.org/10.1214/23-ecp545) · [arXiv 2303.01918v1](https://arxiv.org/pdf/2303.01918v1) · [Passage](https://doi.org/10.1214/23-ecp545)

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

## Proof idea

The first downward crossing estimate gives a uniform negative moment of some positive order. Choose a positive collision tilt within the strict second-moment regime. Hölder’s inequality combines the two estimates at a smaller positive tilt, and conditional Jensen also controls the exponential of the mean count.

## Lean implementation

The library combines its downcrossing and conditional Jensen arguments with its collision estimates.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/mixed.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap.json)
