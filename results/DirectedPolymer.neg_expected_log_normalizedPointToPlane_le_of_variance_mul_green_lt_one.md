# Theorem 13.21 · Uniform bound on minus the expected logarithm of the normalized partition function

[Numbered index](../numbers.html#n13.21) · [DP, Theorem 13.21]

Reader’s guide · Spatial covariance and meetings of two paths · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.FullPathOverlapSecondMomentRegime.C1
#check DirectedPolymer.neg_expected_log_normalizedPointToPlane_le_of_variance_mul_green_lt_one
```

[Dependency map](../maps/DirectedPolymer.neg_expected_log_normalizedPointToPlane_le_of_variance_mul_green_lt_one.html) · [Text](../maps/DirectedPolymer.neg_expected_log_normalizedPointToPlane_le_of_variance_mul_green_lt_one.md) · [Data](../maps/DirectedPolymer.neg_expected_log_normalizedPointToPlane_le_of_variance_mul_green_lt_one.json)

## Mathematical statement

Assume G < ∞ and σ(β)² G < 1. Fix the law of the walk, the disorder law and the admissible inverse temperature. Assume also that the negative part of the logarithm of a normalized site weight is integrable. For every site x and all times m ≤ n, W from (m,x) to n is positive and finite almost surely, log W is integrable and 0 ≤ −E[log W] ≤ 16 C₀ G B².

## Comparison with the literature

**Manuscript comparison**

The paper expresses the loss as a sum of increments. In the strict second-moment regime the library controls its total uniformly in the duration by stopping at the first drop below one half and restarting. The negative part of the logarithm of one normalized weight must be integrable.

**Outstanding reference question**

- Check the numbering and pages against the posted arXiv version when it appears.

[Compare by topic](../comparisons.html#n13.21)

## Setting and notation

- G is the expected number of meetings at positive times for two independent reference walks started together. The variance of one normalized weight is σ(β)².
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.
- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.
- For two independent paths under the polymer law in the same environment, R_(N,k) is the probability of a meeting at time k with terminal time N. It is the sum of squared visit probabilities. R_N is its average over times 1 through N.
- B is the reciprocal of 1 − σ(β)² G in the strict second-moment regime.
- H is the mean of the negative part of log Y. The explicit constant is C₀ = (1 + 16 H)(1 + σ(β)²).

## Scope

- The same bound holds for every duration and starting site. It concerns the expectation of the logarithm of the normalized partition function.
- The proof uses a stopping and restart estimate.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.FullPathOverlapSecondMomentRegime.C1

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.FullPathOverlapSecondMomentRegime.C1
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem neg_expected_log_normalizedPointToPlane_le_of_variance_mul_green_lt_one : (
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
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
    (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d),
    let W := fun η => normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m n hmn x
    (∀ᵐ η ∂P, 0 < W η ∧ W η < ⊤) ∧
    Integrable (fun η => Real.log (W η).toReal) P ∧
    0 ≤ -(∫ η, Real.log (W η).toReal ∂P) ∧
    -(∫ η, Real.log (W η).toReal ∂P) ≤ 16 * C₀ * G.toReal * B ^ 2
)
```

## Related results

- [Theorem 13.22 · Explicit two-sided bounds on mean full-path overlap](../results/DirectedPolymer.expected_full_path_overlap_two_sided_of_variance_mul_green_lt_one.md) · Spatial covariance and meetings of two paths
- [Theorem 13.1 · Mixed second moment for unequal durations](../results/DirectedPolymer.normalizedPointToPlane_mixed_second_moment.md) · Spatial covariance and meetings of two paths
- [Theorem 13.2 · Spatial covariance decay uniform over both durations](../results/DirectedPolymer.normalizedPointToPlane_covariance_tendsto_zero_uniformly.md) · Spatial covariance and meetings of two paths
- [Theorem 13.3 · Expected full-path overlap of order 1/N for a polymer of length N](../results/DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds.md) · Spatial covariance and meetings of two paths

## Cite this result

[DP, Theorem 13.21] · `\cite[Theorem~13.21]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 13.21 in the bibliography](../bibliography.html?q=13.21)

- [Path Overlap submission · Equation (1.9), p. 3, and (3.13)–(3.16), pp. 13–14 (MS)](../bibliography.html#ms-ref-13-21)

The comparison is with the accompanying Path Overlap manuscript. A stopping and restart estimate controls logarithmic loss without requiring a separate negative moment. The two-sided bounds use the stated assumptions on the walk and weights.

Li, Sun, Wei and Zhang, submission copy, Equation (1.9), p. 3, and (3.13)–(3.16), pp. 13–14. The manuscript has no posted identifier in this comparison. The numbered library reference identifies the formal result.

**Source status** · The comparison uses the submission copy checked on 29 December 2026. Page numbers may change in the posted paper.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Zi'an Li, Rongfeng Sun, Ran Wei and Hang Zhang**. Full-path overlap and the order of its mean. Li, Sun, Wei and Zhang, submission copy, Equations (1.11) and (1.13), pp. 3 and 5, and (3.13)–(3.16), pp. 13–14. Comparison with the accompanying manuscript. The paper gives qualitative convergence. The quantitative bounds in the strict second-moment regime use an additional stopping and restart argument in the library.

[Source correspondence for Li, Sun, Wei and Zhang](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/docs/PAPER.md) · Full-Path-Overlap-Lean. The table gives the starting pages in the submission copy checked on 29 December 2026.

## Proof idea

Stop at the first drop of the normalized partition function below one half. Until the drop, control the expected logarithmic loss by increments of the second moment. Restart at the drop and apply the bound for the shorter remaining duration. The uniform second moment bound controls the sum, and translation gives the same estimate for every start.

## Lean implementation

The implementation uses the library’s ratio and resampling estimates, building on the companion calculations.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/mixed.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.neg_expected_log_normalizedPointToPlane_le_of_variance_mul_green_lt_one.json)
