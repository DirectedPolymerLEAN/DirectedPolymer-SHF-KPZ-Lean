# Theorem 14.13 · Logarithmic loss of a weighted mean

[Numbered index](../numbers.html#n14.13) · [DP, Theorem 14.13]

Reader’s guide · Delocalization and removal of a layer · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.OverlapAndLayerRemoval.B5
#check DirectedPolymer.weightedMean_neg_log_expectation_le_expected_overlap_on_Icc
```

[Dependency map](../maps/DirectedPolymer.weightedMean_neg_log_expectation_le_expected_overlap_on_Icc.html) · [Text](../maps/DirectedPolymer.weightedMean_neg_log_expectation_le_expected_overlap_on_Icc.md) · [Data](../maps/DirectedPolymer.weightedMean_neg_log_expectation_le_expected_overlap_on_Icc.json)

## Mathematical statement

**Assumptions**

Fix an upper inverse temperature b > 0 and ε ≥ 0. Assume integrable disorder and a finite exponential moment at b. If ε = 0, require a finite exponential moment at twice the upper inverse temperature as well.

Let Z be the weighted mean of independent copies of the normalized site weight at β, with countable probabilities πᵢ. Divide each weighted term by Z to obtain qᵢ. Then log Z is integrable and 0 ≤ −E[log Z] ≤ ε + C E[∑ᵢ qᵢ²]. One C works for all π and 0 ≤ β ≤ b.

## Comparison with the literature

**Manuscript comparison**

Theorem 14.13 covers inverse temperatures from zero through a fixed upper endpoint b. For integrable disorder and positive error, a finite exponential moment at b suffices. For zero error the library theorem assumes a finite exponential moment at 2b.

**Outstanding reference question**

- Check the numbering and pages against the posted arXiv version when it appears.

[Compare by topic](../comparisons.html#n14.13)

## Setting and notation

- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- The constant is uniform over 0 ≤ β ≤ b. The averaging in the finite free energy estimate uses the overlap at each shorter horizon.
- The additional integrability assumption at twice the upper temperature removes the additive error.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.OverlapAndLayerRemoval.B5

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.OverlapAndLayerRemoval.B5
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem weightedMean_neg_log_expectation_le_expected_overlap_on_Icc : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (b : ℝ) (hb : 0 < b)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (hB : Integrable (fun r : ℝ => Real.exp (b * r)) ν)
  (ε : ℝ) (hε : 0 ≤ ε)
  (hTwo : ε = 0 → Integrable (fun r : ℝ => Real.exp ((2 * b) * r)) ν),
  ∃ C : ℝ, 0 < C ∧
  ∀ β ∈ Set.Icc (0 : ℝ) b, ∃ hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν,
  ∀ {ι : Type v} [Countable ι] {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (π : ι → ℝ)
  (hπ : ∀ i, 0 ≤ π i) (hSum : HasSum π 1)
  (ξ : ι → Ω → ℝ) (hIndep : iIndepFun ξ P)
  (hLaw : ∀ i, IdentDistrib (ξ i) id P ν),
  let Y := fun i η => (normalizedDisorderWeight ν β hExp (ξ i η)).val
  let Z : Ω → ℝ := fun η => ∑' i, π i * Y i η
  let q : ι → Ω → ℝ := fun i η => π i * Y i η / Z η
  let R : Ω → ℝ := fun η => ∑' i, q i η ^ 2
  (∀ᵐ η ∂P, Summable (fun i => π i * Y i η) ∧ 0 < Z η ∧
    HasSum (fun i => q i η) 1 ∧ Summable (fun i => q i η ^ 2)) ∧
  Integrable R P ∧
  Integrable (fun η => Real.log (Z η)) P ∧
  0 ≤ -(∫ η, Real.log (Z η) ∂P) ∧
  -(∫ η, Real.log (Z η) ∂P) ≤ ε + C * (∫ η, R η ∂P)
)
```

## Related results

- [Theorem 14.4 · Weighted bound on the largest visit probability](../results/DirectedPolymer.integral_normalizedPointToPlane_mul_sup_polymerVisitProbability_le.md) · Delocalization and removal of a layer
- [Theorem 14.12 · Overlap after reweighting a countable probability vector](../results/DirectedPolymer.expected_overlap_after_reweighting_ge.md) · Delocalization and removal of a layer
- [Theorem 14.14 · One-layer loss and the overlap at that time](../results/DirectedPolymer.expected_log_partitionFunction_increment_le_expected_overlap_on_Icc.md) · Delocalization and removal of a layer
- [Theorem 14.15 · Finite-volume free energy bound via overlaps at successive durations](../results/DirectedPolymer.neg_normalizedFiniteFreeEnergy_le_average_expected_full_path_overlap_on_Icc.md) · Delocalization and removal of a layer
- [Theorem 14.1 · Delocalization in weak disorder via the expected supremum of visit probabilities](../results/DirectedPolymer.tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder.md) · Delocalization and removal of a layer
- [Theorem 14.2 · Vanishing mean maximal overlap on macroscopic intervals in weak disorder](../results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_weakDisorder.md) · Delocalization and removal of a layer
- [Theorem 14.3 · Average endpoint overlap criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap.md) · Delocalization and removal of a layer

## Cite this result

[DP, Theorem 14.13] · `\cite[Theorem~14.13]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 14.13 in the bibliography](../bibliography.html?q=14.13)

- [Path Overlap submission · Lemma 3.5 (MS)](../bibliography.html#PO-Lemma-3-5)

Compare the layer-removal argument in the Path Overlap manuscript. The estimate for the logarithm is used before averaging over layers. Overlap at a shorter horizon uses its own normalization.

Li, Sun, Wei and Zhang, submission copy, Lemma 3.5, (3.18) and (3.23), pp. 14–15. The manuscript has no posted identifier in this comparison. The numbered library reference identifies the formal result.

**Source status** · The comparison uses the submission copy checked on 29 December 2026. Page numbers may change in the posted paper.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Zi'an Li, Rongfeng Sun, Ran Wei and Hang Zhang**. Full-path overlap and removal of a time layer. Li, Sun, Wei and Zhang, submission copy, Section 3.2, Lemmas 3.3 and 3.5 and Remark 3.4, pp. 12–15. Comparison with the accompanying manuscript. The paper removes a time layer and compares the overlap before and after restoration. The library extends the temperature range and gives a separate reweighting inequality for dependent weights.

[Source correspondence for Li, Sun, Wei and Zhang](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/docs/PAPER.md) · Full-Path-Overlap-Lean. The table gives the starting pages in the submission copy checked on 29 December 2026.

## Proof idea

With a positive error allowance, truncate and renormalize the weights to obtain a uniform second moment bound. With zero allowance use the extra exponential moment directly. The logarithmic loss is then bounded using the sum of squared original probabilities. The reweighting inequality controls this sum by the expected sum of squared new probabilities.

## Lean implementation

The library and the Path Overlap companion share the layer and reweighting calculations. The library covers countable probability vectors.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/delocalization.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.weightedMean_neg_log_expectation_le_expected_overlap_on_Icc.json)
