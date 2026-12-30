# Theorem 13.20 · Exponential collision and overlap bounds for Gaussian disorder

[Numbered index](../numbers.html#n13.20) · [DP, Theorem 13.20]

Reader’s guide · Spatial covariance and meetings of two paths · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B6
#check DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian
```

[Dependency map](../maps/DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian.html) · [Text](../maps/DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian.md) · [Data](../maps/DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian.json)

## Mathematical statement

**Assumptions**

Use the given walk law, an independent environment of common law ν and an admissible β. Fix the starting site unless the bound explicitly ranges over starts.

For Gaussian disorder of any mean and variance v ≥ 0, take a > 0 with Tₐ G < 1. For every starting site x and N ≥ 1, q_1(0,0)/(BN) ≤ E[R_N] ≤ log(B_a B)/(aN). For every r > 0, put θ = r/(r + 2) and K = B^(r(r+1)/2). Then E[exp(θaN R_N)] ≤ E[U_N(θa)] ≤ B_a^θ K^(1−θ).

## Comparison with the literature

**Specialization**

The Gaussian exponential moment evaluates the collision factor explicitly. A bound on the collision count and a bound on its conditional mean concern different random variables.

[Compare by topic](../comparisons.html#n13.20)

## Setting and notation

- G is the expected number of meetings at positive times for two independent reference walks started together. The variance of one normalized weight is σ(β)².
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.
- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.
- For two independent paths under the polymer law in the same environment, R_(N,k) is the probability of a meeting at time k with terminal time N. It is the sum of squared visit probabilities. R_N is its average over times 1 through N.
- B is the reciprocal of 1 − σ(β)² G in the strict second-moment regime.
- The conditional exponential moment of the count of meetings through time N with parameter a is denoted by U_N(a).
- The tilted parameter Tₐ is (1 + σ(β)²) exp(a) − 1. The tilted bound Bₐ is the reciprocal of 1 − Tₐ G.
- The number q_1(0,0) is the probability that the first steps of two independent copies of the walk are equal.

## Scope

- Two polymer paths are conditionally independent in the same environment. Their meeting count starts after time zero.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B6

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B6
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem polymer_collision_exponential_moment_and_full_path_overlap_gaussian : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (μ : ℝ) (v : ℝ≥0) (β : ℝ)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P (gaussianReal μ v))
  (x : LatticeSite d)
  (N : ℕ+) (a : ℝ) (ha : 0 < a) (r : ℝ) (hr : 0 < r),
  let ν := gaussianReal μ v
  let hExp := integrable_exp_mul_gaussianReal (μ := μ) (v := v) β
  let W : ℕ → Ω → ℝ≥0∞ := fun n η =>
    normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η) 0 n (Nat.zero_le _) x
  let w := fun η => gibbsFactor β (fun j => ω j η)
  let U : ℝ → ℕ → Ω → ℝ≥0∞ := fun t n η =>
    if hf : pointToPlanePartitionFunction p (w η) 0 n (Nat.zero_le _) x ≠ ∞ then
      polymerPairExpectation p (w η) 0 n n (Nat.zero_le _) (Nat.zero_le _) x x hf hf
        (fun s s' => ENNReal.ofReal (Real.exp (t * (pathCollisionLocalTime n s s' : ℝ))))
    else 0
  let R : Ω → ℝ := fun η =>
    if hf : pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞ then
      expectedIntervalOverlap p (w η) 0 N (Nat.zero_le _) x hf 1 N
        (Nat.zero_le _) N.property le_rfl
    else 0
  let χ := normalizedDisorderWeightVariance ν β hExp
  let G := referenceWalkCollisionGreenFunction p
  let χa := (1 + χ) * ENNReal.ofReal (Real.exp a) - 1
  let Ba := ((1 - χa * G)⁻¹).toReal
  let B := ((1 - χ * G)⁻¹).toReal
  let θ := r / (r + 2)
  χa * G < 1 →
  (∀ᵐ η ∂P, 0 < W N η ∧ W N η < ⊤ ∧
    pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞) ∧
  Integrable R P ∧ Integrable (fun η => (U (θ * a) N η).toReal) P ∧
  Integrable (fun η => Real.exp (θ * a * (N : ℝ) * R η)) P ∧
  (∫ η, Real.exp (θ * a * (N : ℝ) * R η) ∂P) ≤
    (∫ η, (U (θ * a) N η).toReal ∂P) ∧
  (∫ η, (U (θ * a) N η).toReal ∂P) ≤
    Ba ^ θ * (B ^ (r * (r + 1) / 2)) ^ (1 - θ) ∧
  0 < (referenceWalkCollisionProbability p 1).toReal ∧
  (referenceWalkCollisionProbability p 1).toReal / (B * (N : ℝ)) ≤
    (∫ η, R η ∂P) ∧
  (∫ η, R η ∂P) ≤ Real.log (Ba * B) / (a * (N : ℝ))
)
```

## Related results

- [Theorem 15.13 · Moment bounds for partition functions averaged over starting sites in Gaussian disorder](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.12 · Moments of exponentially normalized laws of Ehrhard type](../results/DirectedPolymer.isEhrhardType_normalized_moment_bounds.md) · Site weights, Gaussian disorder and concentration
- [Theorem 13.19 · Lower bound on the expected full-path overlap](../results/DirectedPolymer.expected_full_path_overlap_ge_of_finite_second_moment.md) · Spatial covariance and meetings of two paths
- [Theorem 13.1 · Mixed second moment for unequal durations](../results/DirectedPolymer.normalizedPointToPlane_mixed_second_moment.md) · Spatial covariance and meetings of two paths
- [Theorem 13.2 · Spatial covariance decay uniform over both durations](../results/DirectedPolymer.normalizedPointToPlane_covariance_tendsto_zero_uniformly.md) · Spatial covariance and meetings of two paths
- [Theorem 13.3 · Expected full-path overlap of order 1/N for a polymer of length N](../results/DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds.md) · Spatial covariance and meetings of two paths

## Cite this result

[DP, Theorem 13.20] · `\cite[Theorem~13.20]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 13.20 in the bibliography](../bibliography.html?q=13.20)

- [Philippe Carmona, Yueyun Hu · p. 433 and Proposition 5.1, (5.1)–(5.3), p. 444 (CH02)](../bibliography.html#CH02-sd)
- [Francis Comets, Quansheng Liu · §1.2, (4)–(5), (9), p. 314, and Remark 1.2, p. 316 (CL17)](../bibliography.html#CL17-sg)

The collision representation is compared with Comets and Liu. The specialization to Gaussian disorder uses the exponential moment of a Gaussian variable. Distinguish an exponential bound for two sampled paths from one for their conditional mean.

**Two-walk background** · Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2)

Published version · §1.2, (4)–(5), (9), p. 314, and Remark 1.2, p. 316 · arXiv 1605.05108v2 · pp. 2–6 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (18)–(19) · The article and the earlier copy agree on the time convention. The initial meeting is counted in both.

The reference calculation averages the field for two independent reference walks. It does not by itself control probabilities under two normalized polymer laws, a maximum over durations or an infinite-volume polymer.

**Comparison** · Philippe Carmona, Yueyun Hu · [On the partition function of a directed polymer in a Gaussian random environment](https://doi.org/10.1007/s004400200213) · [Probability Theory and Related Fields 124(3) (2002), 431–457](https://doi.org/10.1007/s004400200213) · [Article text](https://link.springer.com/content/pdf/10.1007/s004400200213.pdf)

p. 433 and Proposition 5.1, (5.1)–(5.3), p. 444

The disorder in this comparison is Gaussian.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Comets and Liu**. Two walks and spatial covariance. Comets and Liu, journal, (4)–(5) and Proposition 2.1. Comparison from the recorded source review. Check the initial weight. Here meetings are counted strictly after the start. Unequal durations, spatial averaging and the tilted estimates require additional calculations.

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

## Proof idea

Under Gaussian disorder the second moment bound supplies both a lower bound for the expected logarithm and bounds on the negative moments. Insert these into the logarithmic and exponential overlap estimates. Keeping just the first possible meeting in the general lower bound gives the other inequality.

## Lean implementation

The library extends its fixed-path averages, difference walk identities and renewal formulas.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/mixed.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian.json)
