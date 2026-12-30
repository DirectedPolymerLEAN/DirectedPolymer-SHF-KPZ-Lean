# Theorem 14.9 · Visit probabilities after restoring a time layer

[Numbered index](../numbers.html#n14.9) · [DP, Theorem 14.9]

Reader’s guide · Delocalization and removal of a layer · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.OverlapAndLayerRemoval.B1
#check DirectedPolymer.partitionFunction_ratio_and_polymerVisitProbability_restore_time_layer
```

[Dependency map](../maps/DirectedPolymer.partitionFunction_ratio_and_polymerVisitProbability_restore_time_layer.html) · [Text](../maps/DirectedPolymer.partitionFunction_ratio_and_polymerVisitProbability_restore_time_layer.md) · [Data](../maps/DirectedPolymer.partitionFunction_ratio_and_polymerVisitProbability_restore_time_layer.json)

## Mathematical statement

**Assumptions**

Take a positive weight field and a layer strictly after the start. Use the stated finiteness hypotheses for the original and modified partition functions.

Fix positive weights and m < k ≤ n. Suppose the partition functions with and without layer k are finite. If π is the visit law at k without that layer, the ratio of the full partition function to the one with the layer removed is the positive sum of π(y) w(k,y) over y. Dividing each summand by this sum gives the restored visit law.

## Comparison with the literature

**Manuscript comparison**

Grouping paths by their position at the missing layer gives both restoration formulas. The library allows general positive weights provided both partition functions are finite.

**Outstanding reference question**

- Check the numbering and pages against the posted arXiv version when it appears.

[Compare by topic](../comparisons.html#n14.9)

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Each factor is the site weight at the arrival time and position of the step.

## Scope

- Removing a layer replaces its weights by one. It does not remove a walk step.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.OverlapAndLayerRemoval.B1

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.OverlapAndLayerRemoval.B1
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem partitionFunction_ratio_and_polymerVisitProbability_restore_time_layer : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
  (m n : ℕ) (x : LatticeSite d) (k : ℕ+) (hmk : m < (k : ℕ)) (hkn : (k : ℕ) ≤ n)
  (hBefore : pointToPlanePartitionFunction p (weightWithoutTimeLayer w k)
    m n (hmk.le.trans hkn) x ≠ ∞)
  (hAfter : pointToPlanePartitionFunction p w m n (hmk.le.trans hkn) x ≠ ∞),
  let hmn := hmk.le.trans hkn
  let t : Set.Icc m n := ⟨(k : ℕ), hmk.le, hkn⟩
  let w' := weightWithoutTimeLayer w k
  let π := polymerVisitProbability p w' m n hmn x hBefore t
  let a := fun y => π y * (w (k, y)).val
  let Z := ∑' y, a y
  HasSum a ((pointToPlanePartitionFunction p w m n hmn x).toReal /
    (pointToPlanePartitionFunction p w' m n hmn x).toReal) ∧
  0 < Z ∧ ∀ y, polymerVisitProbability p w m n hmn x hAfter t y = a y / Z
)
```

## Related results

- [Theorem 14.10 · Predictive endpoint law after removing the last layer](../results/DirectedPolymer.polymerVisitProbability_without_terminal_layer_eq_predictiveEndpointProbability.md) · Delocalization and removal of a layer
- [Definition 5.11 · Polymer visit probability](../results/DirectedPolymer.polymerVisitProbability.md) · Free energy and critical points
- [Theorem 14.1 · Delocalization in weak disorder via the expected supremum of visit probabilities](../results/DirectedPolymer.tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder.md) · Delocalization and removal of a layer
- [Theorem 14.2 · Vanishing mean maximal overlap on macroscopic intervals in weak disorder](../results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_weakDisorder.md) · Delocalization and removal of a layer
- [Theorem 14.3 · Average endpoint overlap criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap.md) · Delocalization and removal of a layer

## Cite this result

[DP, Theorem 14.9] · `\cite[Theorem~14.9]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 14.9 in the bibliography](../bibliography.html?q=14.9)

- [Path Overlap submission · Lemma 3.3 and Remark 3.4 (MS)](../bibliography.html#PO-Lemma-3-3-and-Remark-3-4)

The Path Overlap manuscript motivates removing one layer. The ratio after restoring the layer is a weighted mean. At the terminal time the law before restoration is the predictive endpoint law.

Li, Sun, Wei and Zhang, submission copy, Proof of Lemma 3.3, display after (3.17), p. 14. The manuscript has no posted identifier in this comparison. The numbered library reference identifies the formal result.

**Source status** · The comparison uses the submission copy checked on 29 December 2026. Page numbers may change in the posted paper.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Zi'an Li, Rongfeng Sun, Ran Wei and Hang Zhang**. Full-path overlap and removal of a time layer. Li, Sun, Wei and Zhang, submission copy, Section 3.2, Lemmas 3.3 and 3.5 and Remark 3.4, pp. 12–15. Comparison with the accompanying manuscript. The paper removes a time layer and compares the overlap before and after restoration. The library extends the temperature range and gives a separate reweighting inequality for dependent weights.

[Source correspondence for Li, Sun, Wei and Zhang](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/docs/PAPER.md) · Full-Path-Overlap-Lean. The table gives the starting pages in the submission copy checked on 29 December 2026.

## Proof idea

Group paths by their position in the missing layer. Restoring the layer multiplies each group’s weight by the site weight there. Sum to obtain the ratio of partition functions, then normalize the groups to recover the visit law.

## Lean implementation

The library and the Path Overlap companion share the layer and reweighting calculations. The library covers countable probability vectors.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/delocalization.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.partitionFunction_ratio_and_polymerVisitProbability_restore_time_layer.json)
