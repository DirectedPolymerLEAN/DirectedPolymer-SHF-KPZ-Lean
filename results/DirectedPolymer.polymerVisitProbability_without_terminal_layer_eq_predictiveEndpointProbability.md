# Theorem 14.10 · Predictive endpoint law after removing the last layer

[Numbered index](../numbers.html#n14.10) · [DP, Theorem 14.10]

Reader’s guide · Delocalization and removal of a layer · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.OverlapAndLayerRemoval.B2
#check DirectedPolymer.polymerVisitProbability_without_terminal_layer_eq_predictiveEndpointProbability
```

[Dependency map](../maps/DirectedPolymer.polymerVisitProbability_without_terminal_layer_eq_predictiveEndpointProbability.html) · [Text](../maps/DirectedPolymer.polymerVisitProbability_without_terminal_layer_eq_predictiveEndpointProbability.md) · [Data](../maps/DirectedPolymer.polymerVisitProbability_without_terminal_layer_eq_predictiveEndpointProbability.json)

## Mathematical statement

**Assumptions**

Use a positive weight field, a nonempty time interval and a finite partition function through the penultimate time.

For m < n and a finite partition function through n − 1, removing the layer at n gives exactly the partition function through n − 1. The endpoint distribution at n then equals the prediction from n − 1.

## Comparison with the literature

**Manuscript comparison**

For the last layer, summing over the last step recovers the preceding partition function. Keeping its destination gives the predictive endpoint law by convolution with the increment distribution.

**Outstanding reference question**

- Check the numbering and pages against the posted arXiv version when it appears.

[Compare by topic](../comparisons.html#n14.10)

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Each factor is the site weight at the arrival time and position of the step.

## Scope

- Removing a layer replaces its weights by one. It does not remove a walk step.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.OverlapAndLayerRemoval.B2

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.OverlapAndLayerRemoval.B2
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem polymerVisitProbability_without_terminal_layer_eq_predictiveEndpointProbability : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
  (m n : ℕ) (hmn : m < n) (x : LatticeSite d)
  (hPrev : pointToPlanePartitionFunction p w m (n - 1)
    (Nat.le_sub_one_of_lt hmn) x ≠ ∞),
  let w' := weightWithoutTimeLayer w ⟨n, Nat.zero_lt_of_lt hmn⟩
  pointToPlanePartitionFunction p w' m n hmn.le x =
    pointToPlanePartitionFunction p w m (n - 1) (Nat.le_sub_one_of_lt hmn) x ∧
  ∃ hf : pointToPlanePartitionFunction p w' m n hmn.le x ≠ ∞,
    ∀ y, polymerVisitProbability p w' m n hmn.le x hf ⟨n, hmn.le, le_rfl⟩ y =
      predictiveEndpointProbability p w m n hmn x hPrev y
)
```

## Related results

- [Theorem 14.9 · Visit probabilities after restoring a time layer](../results/DirectedPolymer.partitionFunction_ratio_and_polymerVisitProbability_restore_time_layer.md) · Delocalization and removal of a layer
- [Theorem 14.11 · Expected log of the normalized partition function after removing one layer](../results/DirectedPolymer.expected_log_partitionFunction_without_time_layer_ge.md) · Delocalization and removal of a layer
- [Theorem 14.1 · Delocalization in weak disorder via the expected supremum of visit probabilities](../results/DirectedPolymer.tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder.md) · Delocalization and removal of a layer
- [Theorem 14.2 · Vanishing mean maximal overlap on macroscopic intervals in weak disorder](../results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_weakDisorder.md) · Delocalization and removal of a layer
- [Theorem 14.3 · Average endpoint overlap criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap.md) · Delocalization and removal of a layer

## Cite this result

[DP, Theorem 14.10] · `\cite[Theorem~14.10]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 14.10 in the bibliography](../bibliography.html?q=14.10)

- [Path Overlap submission · Remark 3.4 and the proof of (3.15), p. 13 (MS)](../bibliography.html#ms-ref-14-10)

The Path Overlap manuscript motivates removing one layer. The ratio after restoring the layer is a weighted mean. At the terminal time the law before restoration is the predictive endpoint law.

Li, Sun, Wei and Zhang, submission copy, Remark 3.4 and the proof of (3.15), p. 13. The manuscript has no posted identifier in this comparison. The numbered library reference identifies the formal result.

**Source status** · The comparison uses the submission copy checked on 29 December 2026. Page numbers may change in the posted paper.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Zi'an Li, Rongfeng Sun, Ran Wei and Hang Zhang**. Full-path overlap and removal of a time layer. Li, Sun, Wei and Zhang, submission copy, Section 3.2, Lemmas 3.3 and 3.5 and Remark 3.4, pp. 12–15. Comparison with the accompanying manuscript. The paper removes a time layer and compares the overlap before and after restoration. The library extends the temperature range and gives a separate reweighting inequality for dependent weights.

[Source correspondence for Li, Sun, Wei and Zhang](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/docs/PAPER.md) · Full-Path-Overlap-Lean. The table gives the starting pages in the submission copy checked on 29 December 2026.

## Proof idea

With the last layer removed, the last step carries only its reference probability. Summing over that step leaves the preceding partition function unchanged. Keeping the endpoint instead gives the convolution of the preceding endpoint law with the step law.

## Lean implementation

The library and the Path Overlap companion share the layer and reweighting calculations. The library covers countable probability vectors.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/delocalization.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.polymerVisitProbability_without_terminal_layer_eq_predictiveEndpointProbability.json)
