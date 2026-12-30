# Theorem 6.9 · Maximal overlap for a countable path law

[Numbered index](../numbers.html#n6.9) · [DP, Theorem 6.9]

Reader’s guide · Visits and overlap · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.LocalizationAndBridges
#check DirectedPolymer.expected_overlap_bounds_for_path_law
```

[Dependency map](../maps/DirectedPolymer.expected_overlap_bounds_for_path_law.html) · [Text](../maps/DirectedPolymer.expected_overlap_bounds_for_path_law.md) · [Data](../maps/DirectedPolymer.expected_overlap_bounds_for_path_law.json)

## Mathematical statement

**Assumptions**

Use a probability mass function on countably many paths, a countable state space, a finite nonempty set of observation indices and a set of paths containing the support.

For a countable path law on a countable state space, the supremum of mean matching probabilities over any set containing its support lies between the expected overlap and its square root. The observation times form a finite nonempty family.

## Comparison with the literature

**Different setting · Manuscript comparison**

The path law may be countable. Taking a supremum over paths avoids assuming an optimizing path exists.

**Outstanding reference question**

- Check the numbering and pages against the posted arXiv version when it appears.

[Compare by topic](../comparisons.html#n6.9)

## Setting and notation

- At each observation index the position map sends a path to a state.

## Scope

- This is an abstract estimate for a path law. It does not require polymer weights.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.LocalizationAndBridges.L0

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.LocalizationAndBridges
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem expected_overlap_bounds_for_path_law : (
∀ {α X ι : Type} [Countable α] [Countable X] [Fintype ι] [Nonempty ι]
    (μ : PMF α) (position : ι → α → X) (S : Set α) (_hS : μ.support ⊆ S),
  let r : α → ℝ := fun a =>
    (∑ k : ι, (PMF.map (position k) μ (position k a)).toReal) / (Fintype.card ι : ℝ)
  let R : ℝ :=
    (∑ k : ι, ∑' y : X, (PMF.map (position k) μ y).toReal ^ 2) / (Fintype.card ι : ℝ)
  (⨆ a : S, r a.val) ^ 2 ≤ R ∧ R ≤ (⨆ a : S, r a.val)
)
```

## Related results

- [Definition 5.12 · Overlap with a fixed path](../results/DirectedPolymer.conditionalOverlap.md) · Free energy and critical points
- [Definition 5.13 · Expected overlap on a time interval](../results/DirectedPolymer.expectedIntervalOverlap.md) · Free energy and critical points
- [Theorem 5.19 · Interval overlap of two independent polymer paths](../results/DirectedPolymer.expectedIntervalOverlap_eq_two_independent_polymer_paths.md) · Free energy and critical points
- [Definition 6.8 · Increments of a path segment](../results/DirectedPolymer.pathSegmentIncrements.md) · Visits and overlap
- [Theorem 6.10 · Conditional overlap bound for a fixed path](../results/DirectedPolymer.conditionalOverlap_sq_le_expectedIntervalOverlap.md) · Visits and overlap

## Cite this result

[DP, Theorem 6.9] · `\cite[Theorem~6.9]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 6.9 in the bibliography](../bibliography.html?q=6.9)

- [Sourav Chatterjee · Proposition 1.4 (Cha19)](../bibliography.html#Cha19-r1)
- [Path Overlap submission · Equations (1.11) and (2.2), pp. 3 and 7 (MS)](../bibliography.html#ms-ref-6-9)

Chatterjee compares overlap with the best deterministic target. Here the path law can be countable and the observation times form the specified finite family. Taking a supremum requires no prior existence of a maximizer.

Li, Sun, Wei and Zhang, submission copy, Equations (1.11) and (2.2), pp. 3 and 7. The library bounds the supremum over permitted target paths for a countable path law. The paper’s simultaneous choice of a family of favorite paths in Section 5 involves a different requirement.

**Deterministic overlap comparison** · Sourav Chatterjee · [Proof of the Path Localization Conjecture for Directed Polymers](https://doi.org/10.1007/s00220-019-03533-1) · [Communications in Mathematical Physics 370(2) (2019), 703–717](https://doi.org/10.1007/s00220-019-03533-1) · Published text · [arXiv 1806.04220v2](https://arxiv.org/pdf/1806.04220v2)

Published version · Definition 1.1 and (1.1), p. 704, Proposition 1.4, p. 705, proof pp. 707–708 · arXiv 1806.04220v2 · Definition 1.1, (1.1) and Proposition 1.4, p. 2, proof p. 6 · The proposition concerns a probability law on paths. The disorder assumptions for Theorem 1.5 play no role.

Chatterjee maximizes over the finite nearest-neighbor path space. The library takes a supremum over any set containing the support of a countable law and uses a nonempty finite family of observations. Neither localization at low temperature nor a maximizer is assumed.

**Source status** · The comparison uses the submission copy checked on 29 December 2026. Page numbers may change in the posted paper.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**S. Chatterjee**. Proof of the Path Localization Conjecture for Directed Polymers. Communications in Mathematical Physics 370 · Definition 1.1 and (1.1), p. 704 · Proposition 1.4, p. 705, proof pp. 707–708 · Lemmas 2.5–2.7, pp. 711–713. Passage checked. Chatterjee compares the overlap of two independent paths with the best fixed target for a law on finite nearest-neighbor paths. The library also handles countable path spaces and shorter observation intervals. The derivative in the proof of Lemma 2.6 concerns a visit probability. The library treats fixed bounded observables and the logarithm of the partition function separately.

- Sourav Chatterjee · [Proof of the Path Localization Conjecture for Directed Polymers](https://doi.org/10.1007/s00220-019-03533-1) · [Communications in Mathematical Physics 370(2) (2019), 703–717](https://doi.org/10.1007/s00220-019-03533-1) · [arXiv 1806.04220v2](https://arxiv.org/pdf/1806.04220v2) · [Passage](https://doi.org/10.1007/s00220-019-03533-1)

## Proof idea

The average over paths gives the lower bound for the supremum because the allowed set contains the support. At each time the squared probability of a chosen site is at most the sum of squared marginal probabilities. Cauchy–Schwarz in time gives the upper bound.

## Lean implementation

These definitions and proofs extend the library’s finite-volume path construction and visit identities.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/overlap.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.expected_overlap_bounds_for_path_law.json)
