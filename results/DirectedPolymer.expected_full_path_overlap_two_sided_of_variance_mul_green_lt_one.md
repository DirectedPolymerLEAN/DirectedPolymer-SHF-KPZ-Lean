# Theorem 13.22 · Explicit two-sided bounds on mean full-path overlap

[Numbered index](../numbers.html#n13.22) · [DP, Theorem 13.22]

Reader’s guide · Spatial covariance and meetings of two paths · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.FullPathOverlapSecondMomentRegime.C2
#check DirectedPolymer.expected_full_path_overlap_two_sided_of_variance_mul_green_lt_one
```

[Dependency map](../maps/DirectedPolymer.expected_full_path_overlap_two_sided_of_variance_mul_green_lt_one.html) · [Text](../maps/DirectedPolymer.expected_full_path_overlap_two_sided_of_variance_mul_green_lt_one.md) · [Data](../maps/DirectedPolymer.expected_full_path_overlap_two_sided_of_variance_mul_green_lt_one.json)

## Mathematical statement

Assume G < ∞ and σ(β)² G < 1. Fix the law of the walk, the disorder law and the admissible inverse temperature. Assume also that the negative part of the logarithm of a normalized site weight is integrable. Let q be the probability that two independent first steps agree. Choose a > 0 with Tₐ G < 1, where Tₐ = (1 + σ(β)²) exp(a) − 1, and put B_a = 1/(1 − Tₐ G). For every starting site x and N ≥ 1, 0 < q/(BN) ≤ E[R_N] ≤ (log B_a + 32 C₀ G B²)/(aN).

## Comparison with the literature

**Manuscript comparison**

The explicit constants come from the library. The lower bound retains the first-step meeting probability. The upper bound combines Theorem 13.21 with an exponential weight on the number of meetings. The qualitative limit alone gives no rate.

**Outstanding reference question**

- Check the numbering and pages against the posted arXiv version when it appears.

[Compare by topic](../comparisons.html#n13.22)

## Setting and notation

- G is the expected number of meetings at positive times for two independent reference walks started together. The variance of one normalized weight is σ(β)².
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.
- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.
- For two independent paths under the polymer law in the same environment, R_(N,k) is the probability of a meeting at time k with terminal time N. It is the sum of squared visit probabilities. R_N is its average over times 1 through N.
- B is the reciprocal of 1 − σ(β)² G in the strict second-moment regime.
- H is the mean of the negative part of log Y. The explicit constant is C₀ = (1 + 16 H)(1 + σ(β)²).
- The tilted parameter Tₐ is (1 + σ(β)²) exp(a) − 1. The tilted bound Bₐ is the reciprocal of 1 − Tₐ G.

## Scope

- The overlap is averaged over the environment. The constants are uniform in duration and starting site.
- The stopping and restart estimate and its rate consequence extend the qualitative overlap comparison.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.FullPathOverlapSecondMomentRegime.C2

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.FullPathOverlapSecondMomentRegime.C2
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem expected_full_path_overlap_two_sided_of_variance_mul_green_lt_one : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun z : ℝ => Real.exp (β * z)) ν)
  (hLog : Integrable (fun z => max 0 (-Real.log (normalizedDisorderWeight ν β hExp z).val)) ν),
  let χ := normalizedDisorderWeightVariance ν β hExp
  let G := referenceWalkCollisionGreenFunction p
  let H := ∫ z, max 0 (-Real.log (normalizedDisorderWeight ν β hExp z).val) ∂ν
  let B := ((1 - χ * G)⁻¹).toReal
  let C₀ := (1 + 16 * H) * (1 + χ.toReal)
  G < ⊤ → χ * G < 1 →
  ∀ a : ℝ, 0 < a →
  let χa := (1 + χ) * ENNReal.ofReal (Real.exp a) - 1
  let Ba := ((1 - χa * G)⁻¹).toReal
  χa * G < 1 →
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (x : LatticeSite d) (N : ℕ+),
    let w := fun η => gibbsFactor β (fun j => ω j η)
    let R : Ω → ℝ := fun η =>
      if hf : pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞ then
        expectedIntervalOverlap p (w η) 0 N (Nat.zero_le _) x hf 1 N
          (Nat.zero_le _) N.property le_rfl
      else 0
    (∀ᵐ η ∂P, pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞) ∧
    Integrable R P ∧
    0 < (referenceWalkCollisionProbability p 1).toReal ∧
    (referenceWalkCollisionProbability p 1).toReal / (B * (N : ℝ)) ≤ (∫ η, R η ∂P) ∧
    (∫ η, R η ∂P) ≤ (Real.log Ba + 32 * C₀ * G.toReal * B ^ 2) / (a * (N : ℝ))
)
```

## Related results

- [Theorem 13.21 · Uniform bound on minus the expected logarithm of the normalized partition function](../results/DirectedPolymer.neg_expected_log_normalizedPointToPlane_le_of_variance_mul_green_lt_one.md) · Spatial covariance and meetings of two paths
- [Theorem 13.3 · Expected full-path overlap of order 1/N for a polymer of length N](../results/DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds.md) · Spatial covariance and meetings of two paths
- [Theorem 13.1 · Mixed second moment for unequal durations](../results/DirectedPolymer.normalizedPointToPlane_mixed_second_moment.md) · Spatial covariance and meetings of two paths
- [Theorem 13.2 · Spatial covariance decay uniform over both durations](../results/DirectedPolymer.normalizedPointToPlane_covariance_tendsto_zero_uniformly.md) · Spatial covariance and meetings of two paths

## Cite this result

[DP, Theorem 13.22] · `\cite[Theorem~13.22]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 13.22 in the bibliography](../bibliography.html?q=13.22)

- [Path Overlap submission · Equations (1.11) and (1.13), pp. 3 and 5 (MS)](../bibliography.html#ms-ref-13-22)

The comparison is with the accompanying Path Overlap manuscript. A stopping and restart estimate controls logarithmic loss without requiring a separate negative moment. The two-sided bounds use the stated assumptions on the walk and weights.

Li, Sun, Wei and Zhang, submission copy, Equations (1.11) and (1.13), pp. 3 and 5. The manuscript has no posted identifier in this comparison. The numbered library reference identifies the formal result.

**Source status** · The comparison uses the submission copy checked on 29 December 2026. Page numbers may change in the posted paper.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Zi'an Li, Rongfeng Sun, Ran Wei and Hang Zhang**. Full-path overlap and the order of its mean. Li, Sun, Wei and Zhang, submission copy, Equations (1.11) and (1.13), pp. 3 and 5, and (3.13)–(3.16), pp. 13–14. Comparison with the accompanying manuscript. The paper gives qualitative convergence. The quantitative bounds in the strict second-moment regime use an additional stopping and restart argument in the library.

[Source correspondence for Li, Sun, Wei and Zhang](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/docs/PAPER.md) · Full-Path-Overlap-Lean. The table gives the starting pages in the submission copy checked on 29 December 2026.

## Proof idea

Retain the first-step meeting probability in the lower bound and use the uniform second moment estimate for the denominator. For the upper bound insert the uniform expected logarithmic loss into the estimate from the tilted collision count. Neither bound depends on the starting site.

## Lean implementation

The implementation uses the library’s ratio and resampling estimates, building on the companion calculations.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/mixed.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.expected_full_path_overlap_two_sided_of_variance_mul_green_lt_one.json)
