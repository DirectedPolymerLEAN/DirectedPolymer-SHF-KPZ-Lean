# Theorem 6.10 · Conditional overlap bound for a fixed path

[Numbered index](../numbers.html#n6.10) · [DP, Theorem 6.10]

Reader’s guide · Visits and overlap · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.LocalizationAndBridges
#check DirectedPolymer.conditionalOverlap_sq_le_expectedIntervalOverlap
```

[Dependency map](../maps/DirectedPolymer.conditionalOverlap_sq_le_expectedIntervalOverlap.html) · [Text](../maps/DirectedPolymer.conditionalOverlap_sq_le_expectedIntervalOverlap.md) · [Data](../maps/DirectedPolymer.conditionalOverlap_sq_le_expectedIntervalOverlap.json)

## Mathematical statement

Take positive site weights and a finite free partition function from (m,x) to time N. Choose m ≤ a ≤ b ≤ N. Both endpoints of the observation interval count. The squared conditional overlap of each path is bounded by the expected overlap on the interval.

## Comparison with the literature

**Different setting · Manuscript comparison**

The path law may be countable. Taking a supremum over paths avoids assuming an optimizing path exists.

**Outstanding reference question**

- Check the numbering and pages against the posted arXiv version when it appears.

[Compare by topic](../comparisons.html#n6.10)

## Setting and notation

- For times m ≤ n, a path starting at x at time m collects the weights of its arrivals at times m + 1 through n. A free endpoint means summing over all terminal sites.
- For a fixed terminal time N, the visit probability at a time j ≤ N uses the polymer law up to N. An interval from a to b includes both endpoints.

## Scope

- The upper bound applies to every path of duration N − m, including paths outside the support.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.LocalizationAndBridges.L1

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.LocalizationAndBridges
```

## Obtain both overlap bounds on a given interval

Choose a path in the support for the interval from a through b and apply the upper bound to that same path. All visit probabilities use the polymer law ending at N, even when b is earlier.

```lean
import DirectedPolymer.FiniteVolume.Overlaps
import DirectedPolymer.LocalizationAndBridges

open DirectedPolymer
open scoped ENNReal

example {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hm : m ≤ N) (x : LatticeSite d)
    (hf : DirectedPolymer.pointToPlanePartitionFunction p w m N hm x ≠ ∞)
    (a b : ℕ) (ha : m ≤ a) (hab : a ≤ b) (hb : b ≤ N) :
    let r := DirectedPolymer.conditionalOverlap p w m N hm x hf a b ha hab hb
    let R := DirectedPolymer.expectedIntervalOverlap p w m N hm x hf a b ha hab hb
    ∃ s ∈ (DirectedPolymer.polymerMeasure p w m N hm x hf).support,
      R ≤ r s ∧ (r s) ^ 2 ≤ R := by
  intro r R
  obtain ⟨s, hs, hl⟩ :=
    DirectedPolymer.exists_mem_support_expectedIntervalOverlap_le_conditionalOverlap
      p w m N hm x hf a b ha hab hb
  exact ⟨s, hs, hl,
    DirectedPolymer.conditionalOverlap_sq_le_expectedIntervalOverlap
      p w m N hm x hf a b ha hab hb s⟩
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem conditionalOverlap_sq_le_expectedIntervalOverlap : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N hmN x ≠ ∞)
    (a b : ℕ) (hma : m ≤ a) (hab : a ≤ b) (hbN : b ≤ N),
  let r := conditionalOverlap p w m N hmN x hFinite a b hma hab hbN
  let R := expectedIntervalOverlap p w m N hmN x hFinite a b hma hab hbN
  ∀ s : PathIncrements d (N - m), (r s) ^ 2 ≤ R
)
```

## Related results

- [Theorem 5.19 · Interval overlap of two independent polymer paths](../results/DirectedPolymer.expectedIntervalOverlap_eq_two_independent_polymer_paths.md) · Free energy and critical points
- [Definition 5.13 · Expected overlap on a time interval](../results/DirectedPolymer.expectedIntervalOverlap.md) · Free energy and critical points
- [Definition 5.12 · Overlap with a fixed path](../results/DirectedPolymer.conditionalOverlap.md) · Free energy and critical points
- [Theorem 6.9 · Maximal overlap for a countable path law](../results/DirectedPolymer.expected_overlap_bounds_for_path_law.md) · Visits and overlap
- [Theorem 6.2 · Existence of a path with at least average overlap](../results/DirectedPolymer.exists_mem_support_expectedIntervalOverlap_le_conditionalOverlap.md) · Visits and overlap

## Cite this result

[DP, Theorem 6.10] · `\cite[Theorem~6.10]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 6.10 in the bibliography](../bibliography.html?q=6.10)

- [Sourav Chatterjee · Proposition 1.4 (Cha19)](../bibliography.html#Cha19-r1)
- [Path Overlap submission · Equations (1.11) and (2.2), pp. 3 and 7 (MS)](../bibliography.html#ms-ref-6-9)

Chatterjee compares overlap with the best deterministic target. Here the path law can be countable and the observation times form the specified finite family. Taking a supremum requires no prior existence of a maximizer.

Li, Sun, Wei and Zhang, submission copy, Equations (1.11) and (2.2), pp. 3 and 7. Cauchy–Schwarz bounds the square of the conditional overlap of each fixed path by the mean overlap for that interval.

**Deterministic overlap comparison** · Sourav Chatterjee · [Proof of the Path Localization Conjecture for Directed Polymers](https://doi.org/10.1007/s00220-019-03533-1) · [Communications in Mathematical Physics 370(2) (2019), 703–717](https://doi.org/10.1007/s00220-019-03533-1) · Published text · [arXiv 1806.04220v2](https://arxiv.org/pdf/1806.04220v2)

Published version · Definition 1.1 and (1.1), p. 704, Proposition 1.4, p. 705, proof pp. 707–708 · arXiv 1806.04220v2 · Definition 1.1, (1.1) and Proposition 1.4, p. 2, proof p. 6 · The proposition concerns a probability law on paths. The disorder assumptions for Theorem 1.5 play no role.

Cauchy–Schwarz gives the lower bound on expected overlap for each fixed target before taking any supremum. The library keeps the same polymer horizon and uses the stated observation interval.

**Source status** · The comparison uses the submission copy checked on 29 December 2026. Page numbers may change in the posted paper.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**S. Chatterjee**. Proof of the Path Localization Conjecture for Directed Polymers. Communications in Mathematical Physics 370 · Definition 1.1 and (1.1), p. 704 · Proposition 1.4, p. 705, proof pp. 707–708 · Lemmas 2.5–2.7, pp. 711–713. Passage checked. Chatterjee compares the overlap of two independent paths with the best fixed target for a law on finite nearest-neighbor paths. The library also handles countable path spaces and shorter observation intervals. The derivative in the proof of Lemma 2.6 concerns a visit probability. The library treats fixed bounded observables and the logarithm of the partition function separately.

- Sourav Chatterjee · [Proof of the Path Localization Conjecture for Directed Polymers](https://doi.org/10.1007/s00220-019-03533-1) · [Communications in Mathematical Physics 370(2) (2019), 703–717](https://doi.org/10.1007/s00220-019-03533-1) · [arXiv 1806.04220v2](https://arxiv.org/pdf/1806.04220v2) · [Passage](https://doi.org/10.1007/s00220-019-03533-1)

## Proof idea

Apply Cauchy–Schwarz to the average of the visit probabilities along the fixed path. At each time bound the square of the selected probability by the sum of squares over all sites.

## Lean implementation

These definitions and proofs extend the library’s finite-volume path construction and visit identities.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/overlap.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.conditionalOverlap_sq_le_expectedIntervalOverlap.json)
