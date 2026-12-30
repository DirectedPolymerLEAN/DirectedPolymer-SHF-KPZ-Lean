# Theorem 13.3 · Expected full-path overlap of order 1/N for a polymer of length N

[Numbered index](../numbers.html#n13.3) · [DP, Theorem 13.3]

Reader’s guide · Spatial covariance and meetings of two paths · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.FullPathOverlapSecondMomentRegime.C3
#check DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds
```

[Dependency map](../maps/DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds.html) · [Text](../maps/DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds.md) · [Data](../maps/DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds.json)

## Mathematical statement

Assume G < ∞ and σ(β)² G < 1. Fix the law of the walk, the disorder law and the admissible inverse temperature. Assume also that the negative part of the logarithm of a normalized site weight is integrable. There are positive constants c and C such that c/N ≤ E[R_N] ≤ C/N for every site x and N ≥ 1. The same constants work on every probability space carrying the prescribed independent disorder.

## Comparison with the literature

**Manuscript comparison**

The submission considers simple symmetric walk with independent, identically distributed disorder of mean zero and variance one. The absolute value of the disorder has a finite exponential moment at some positive parameter. Fix a positive inverse temperature at which the exponential moment of the disorder is finite. If the limiting normalized free energy is zero, the expected full-path overlap tends to zero as the duration tends to infinity. For Theorem 13.3 let G be the expected number of positive-time meetings of two independent reference walks started together. Let σ(β)² be the variance of a normalized site weight. Assume that G is finite, σ(β)² G < 1 and the negative part of the logarithm of a normalized site weight is integrable. For a fixed model and admissible inverse temperature, the expected full-path overlap lies between two positive constants times 1/N, uniformly over durations N ≥ 1.

**Outstanding reference question**

- Check the numbering and pages against the posted arXiv version when it appears.

[Compare by topic](../comparisons.html#n13.3)

## Setting and notation

- G is the expected number of meetings at positive times for two independent reference walks started together. The variance of one normalized weight is σ(β)².
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.
- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.
- For two independent paths under the polymer law in the same environment, R_(N,k) is the probability of a meeting at time k with terminal time N. It is the sum of squared visit probabilities. R_N is its average over times 1 through N.
- B is the reciprocal of 1 − σ(β)² G in the strict second-moment regime.

## Scope

- The overlap is averaged over the environment. The constants are uniform in duration and starting site.
- The stopping and restart estimate and its rate consequence extend the qualitative overlap comparison.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.FullPathOverlapSecondMomentRegime.C3

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.FullPathOverlapSecondMomentRegime.C3
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem exists_two_sided_expected_full_path_overlap_bounds : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun z : ℝ => Real.exp (β * z)) ν)
  (hLog : Integrable (fun z => max 0 (-Real.log (normalizedDisorderWeight ν β hExp z).val)) ν),
  let χ := normalizedDisorderWeightVariance ν β hExp
  let G := referenceWalkCollisionGreenFunction p
  G < ⊤ → χ * G < 1 →
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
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
    c / (N : ℝ) ≤ (∫ η, R η ∂P) ∧ (∫ η, R η ∂P) ≤ C / (N : ℝ)
)
```

## Related results

- [Theorem 13.19 · Lower bound on the expected full-path overlap](../results/DirectedPolymer.expected_full_path_overlap_ge_of_finite_second_moment.md) · Spatial covariance and meetings of two paths
- [Theorem 13.18 · Mean overlap bound from a logarithmic moment](../results/DirectedPolymer.expected_full_path_overlap_le_of_log_moment.md) · Spatial covariance and meetings of two paths
- [Theorem 13.23 · Uniform exponential moments of the meeting count and its conditional mean](../results/DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap.md) · Spatial covariance and meetings of two paths
- [Theorem 13.24 · Logarithmic bound on the conditional mean meeting count over all durations](../results/DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le.md) · Spatial covariance and meetings of two paths
- [Theorem 13.22 · Explicit two-sided bounds on mean full-path overlap](../results/DirectedPolymer.expected_full_path_overlap_two_sided_of_variance_mul_green_lt_one.md) · Spatial covariance and meetings of two paths
- [Definition 5.13 · Expected overlap on a time interval](../results/DirectedPolymer.expectedIntervalOverlap.md) · Free energy and critical points
- [Theorem 13.1 · Mixed second moment for unequal durations](../results/DirectedPolymer.normalizedPointToPlane_mixed_second_moment.md) · Spatial covariance and meetings of two paths
- [Theorem 13.2 · Spatial covariance decay uniform over both durations](../results/DirectedPolymer.normalizedPointToPlane_covariance_tendsto_zero_uniformly.md) · Spatial covariance and meetings of two paths

## Cite this result

[DP, Theorem 13.3] · `\cite[Theorem~13.3]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 13.3 in the bibliography](../bibliography.html?q=13.3)

- [Path Overlap submission · Theorem 1.2(2) (MS)](../bibliography.html#PO-Theorem-1-2-2-)

The comparison is with the accompanying Path Overlap manuscript. A stopping and restart estimate controls logarithmic loss without requiring a separate negative moment. The two-sided bounds use the stated assumptions on the walk and weights.

Li, Sun, Wei and Zhang, submission copy, Assumption (1.6), p. 3, and Theorem 1.2(2), (1.13), pp. 4–5. The manuscript has no posted identifier in this comparison. The numbered library reference identifies the formal result.

**Source status** · The comparison uses the submission copy checked on 29 December 2026. Page numbers may change in the posted paper.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Zi'an Li, Rongfeng Sun, Ran Wei and Hang Zhang**. Full-path overlap and the order of its mean. Li, Sun, Wei and Zhang, submission copy, Equations (1.11) and (1.13), pp. 3 and 5, and (3.13)–(3.16), pp. 13–14. Comparison with the accompanying manuscript. The paper gives qualitative convergence. The quantitative bounds in the strict second-moment regime use an additional stopping and restart argument in the library.

[Source correspondence for Li, Sun, Wei and Zhang](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/docs/PAPER.md) · Full-Path-Overlap-Lean. The table gives the starting pages in the submission copy checked on 29 December 2026.

## Proof idea

Choose a small positive collision tilt using the finite collision sum and the strict second-moment inequality. Apply the two-sided overlap estimate at this fixed tilt. Its constants depend only on the model and the lower constant is positive because the walks can make the same first step.

## Lean implementation

The implementation uses the library’s ratio and resampling estimates, building on the companion calculations.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/mixed.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds.json)
