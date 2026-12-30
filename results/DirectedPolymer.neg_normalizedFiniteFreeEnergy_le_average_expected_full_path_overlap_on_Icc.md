# Theorem 14.15 · Finite-volume free energy bound via overlaps at successive durations

[Numbered index](../numbers.html#n14.15) · [DP, Theorem 14.15]

Reader’s guide · Delocalization and removal of a layer · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.OverlapAndLayerRemoval.B7
#check DirectedPolymer.neg_normalizedFiniteFreeEnergy_le_average_expected_full_path_overlap_on_Icc
```

[Dependency map](../maps/DirectedPolymer.neg_normalizedFiniteFreeEnergy_le_average_expected_full_path_overlap_on_Icc.html) · [Text](../maps/DirectedPolymer.neg_normalizedFiniteFreeEnergy_le_average_expected_full_path_overlap_on_Icc.md) · [Data](../maps/DirectedPolymer.neg_normalizedFiniteFreeEnergy_le_average_expected_full_path_overlap_on_Icc.json)

## Mathematical statement

Fix an upper inverse temperature b > 0 and ε ≥ 0. Assume integrable disorder and a finite exponential moment at b. If ε = 0, require a finite exponential moment at twice the upper inverse temperature as well. For N ≥ 1, −F_N is at most ε plus C times the average of E[R_n] over n = 1,…,N. Each R_n uses its own terminal time n. One C works for all β in [0,b], dimensions, step laws, starting sites and N.

## Comparison with the literature

**Manuscript comparison**

Each term in the average uses its own terminal time. The library allows general increments and one constant across the full temperature interval starting at zero. Its zero-error bound uses the additional exponential moment at twice the upper endpoint.

**Outstanding reference question**

- Check the numbering and pages against the posted arXiv version when it appears.

[Compare by topic](../comparisons.html#n14.15)

## Setting and notation

- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.
- For two independent paths under the polymer law in the same environment, R_(N,k) is the probability of a meeting at time k with terminal time N. It is the sum of squared visit probabilities. R_N is its average over times 1 through N.
- F is the normalized free energy. A subscript indicates the finite horizon. The outer expectation averages over disorder.

## Scope

- The constant is uniform over 0 ≤ β ≤ b. The averaging in the finite free energy estimate uses the overlap at each shorter horizon.
- The additional integrability assumption at twice the upper temperature removes the additive error.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.OverlapAndLayerRemoval.B7

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.OverlapAndLayerRemoval.B7
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem neg_normalizedFiniteFreeEnergy_le_average_expected_full_path_overlap_on_Icc : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (b : ℝ) (hb : 0 < b)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (hB : Integrable (fun r : ℝ => Real.exp (b * r)) ν)
  (ε : ℝ) (hε : 0 ≤ ε)
  (hTwo : ε = 0 → Integrable (fun r : ℝ => Real.exp ((2 * b) * r)) ν),
  ∃ C : ℝ, 0 < C ∧
  ∀ β ∈ Set.Icc (0 : ℝ) b, ∃ hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν,
  ∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω] (p : PMF (LatticeSite d))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (N : ℕ+),
  let R : ℕ+ → Ω → ℝ := fun N η =>
    let w := gibbsFactor β (fun j => ω j η)
    if h : pointToPlanePartitionFunction p w 0 N (Nat.zero_le _) x ≠ ∞ then
      expectedIntervalOverlap p w 0 N (Nat.zero_le _) x h
        1 N (Nat.zero_le _) N.property le_rfl
    else 0
  let F := normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep x N
  (∀ᵐ η ∂P, ∀ N : ℕ+,
    pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η))
      0 N (Nat.zero_le _) x ≠ ∞) ∧
  (∀ n : ℕ+, Integrable (R n) P) ∧
  -F ≤ ε + C / (N : ℝ) *
    (∑ i ∈ Finset.range (N : ℕ), ∫ η, R ⟨i + 1, Nat.succ_pos i⟩ η ∂P)
)
```

## Related results

- [Theorem 14.4 · Weighted bound on the largest visit probability](../results/DirectedPolymer.integral_normalizedPointToPlane_mul_sup_polymerVisitProbability_le.md) · Delocalization and removal of a layer
- [Theorem 14.12 · Overlap after reweighting a countable probability vector](../results/DirectedPolymer.expected_overlap_after_reweighting_ge.md) · Delocalization and removal of a layer
- [Theorem 14.13 · Logarithmic loss of a weighted mean](../results/DirectedPolymer.weightedMean_neg_log_expectation_le_expected_overlap_on_Icc.md) · Delocalization and removal of a layer
- [Theorem 14.14 · One-layer loss and the overlap at that time](../results/DirectedPolymer.expected_log_partitionFunction_increment_le_expected_overlap_on_Icc.md) · Delocalization and removal of a layer
- [Theorem 14.1 · Delocalization in weak disorder via the expected supremum of visit probabilities](../results/DirectedPolymer.tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder.md) · Delocalization and removal of a layer
- [Theorem 14.2 · Vanishing mean maximal overlap on macroscopic intervals in weak disorder](../results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_weakDisorder.md) · Delocalization and removal of a layer
- [Theorem 14.3 · Average endpoint overlap criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap.md) · Delocalization and removal of a layer

## Cite this result

[DP, Theorem 14.15] · `\cite[Theorem~14.15]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 14.15 in the bibliography](../bibliography.html?q=14.15)

- [Path Overlap submission · Lemma 3.3 and Remark 3.4 (MS)](../bibliography.html#PO-Lemma-3-3-and-Remark-3-4)

Compare the layer-removal argument in the Path Overlap manuscript. The estimate for the logarithm is used before averaging over layers. Overlap at a shorter horizon uses its own normalization.

Li, Sun, Wei and Zhang, submission copy, Lemma 3.3 and Remark 3.4, (3.11)–(3.14), pp. 12–13. The manuscript has no posted identifier in this comparison. The numbered library reference identifies the formal result.

**Source status** · The comparison uses the submission copy checked on 29 December 2026. Page numbers may change in the posted paper.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Zi'an Li, Rongfeng Sun, Ran Wei and Hang Zhang**. Full-path overlap and removal of a time layer. Li, Sun, Wei and Zhang, submission copy, Section 3.2, Lemmas 3.3 and 3.5 and Remark 3.4, pp. 12–15. Comparison with the accompanying manuscript. The paper removes a time layer and compares the overlap before and after restoration. The library extends the temperature range and gives a separate reweighting inequality for dependent weights.

[Source correspondence for Li, Sun, Wei and Zhang](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/docs/PAPER.md) · Full-Path-Overlap-Lean. The table gives the starting pages in the submission copy checked on 29 December 2026.

## Proof idea

At each terminal time average the bound for the expected logarithmic loss over the possible layers in that polymer. This gives its full-path overlap. Sum the losses over successive terminal times. The logarithms telescope, and division by the final duration gives the bound.

## Lean implementation

The library and the Path Overlap companion share the layer and reweighting calculations. The library covers countable probability vectors.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/delocalization.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.neg_normalizedFiniteFreeEnergy_le_average_expected_full_path_overlap_on_Icc.json)
