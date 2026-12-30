# Theorem 6.2 · Existence of a path with at least average overlap

[Numbered index](../numbers.html#n6.2) · [DP, Theorem 6.2]

Reader’s guide · Visits and overlap · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.LocalizationAndBridges
#check DirectedPolymer.exists_mem_support_expectedIntervalOverlap_le_conditionalOverlap
```

[Dependency map](../maps/DirectedPolymer.exists_mem_support_expectedIntervalOverlap_le_conditionalOverlap.html) · [Text](../maps/DirectedPolymer.exists_mem_support_expectedIntervalOverlap_le_conditionalOverlap.md) · [Data](../maps/DirectedPolymer.exists_mem_support_expectedIntervalOverlap_le_conditionalOverlap.json)

## Mathematical statement

**Assumptions**

Take positive site weights and a finite free partition function from (m,x) to time N. Choose m ≤ a ≤ b ≤ N. Both endpoints of the observation interval count.

Some positive-probability path has conditional overlap at least the expected overlap. Choose the path for the given interval.

## Comparison with the literature

**Deduction · Manuscript comparison**

Averaging over the support yields a path with at least average overlap even if the supremum is unattained.

**Outstanding reference question**

- Check the numbering and pages against the posted arXiv version when it appears.

[Compare by topic](../comparisons.html#n6.2)

## Setting and notation

- For times m ≤ n, a path starting at x at time m collects the weights of its arrivals at times m + 1 through n. A free endpoint means summing over all terminal sites.
- For a fixed terminal time N, the visit probability at a time j ≤ N uses the polymer law up to N. An interval from a to b includes both endpoints.

## Scope

- The witness is in the support and may depend on the interval. It need not maximize the overlap.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.LocalizationAndBridges.L2

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.LocalizationAndBridges
```

## Choose a path for an interior interval

The terminal time N stays fixed when observing a through b. The path returned by this application can depend on the interval. The second example takes the whole time interval and adds an upper bound.

```lean
import DirectedPolymer.LocalizationAndBridges

open DirectedPolymer
open scoped ENNReal

example {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hm : m ≤ N) (x : LatticeSite d)
    (hf : pointToPlanePartitionFunction p w m N hm x ≠ ∞)
    (a b : ℕ) (ha : m ≤ a) (hab : a ≤ b) (hb : b ≤ N) :
    let r := conditionalOverlap p w m N hm x hf a b ha hab hb
    let R := expectedIntervalOverlap p w m N hm x hf a b ha hab hb
    ∃ s ∈ (polymerMeasure p w m N hm x hf).support, R ≤ r s := by
  exact exists_mem_support_expectedIntervalOverlap_le_conditionalOverlap
    p w m N hm x hf a b ha hab hb
```

## Find a path whose overlap is at least the average

Use the same interval and field throughout. The witness lies in the support and satisfies a second bound as well.

```lean
import DirectedPolymer.LocalizationAndBridges

open DirectedPolymer
open scoped ENNReal

example {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hm : m ≤ N) (x : LatticeSite d)
    (hf : pointToPlanePartitionFunction p w m N hm x ≠ ∞) :
    let r := conditionalOverlap p w m N hm x hf m N le_rfl hm le_rfl
    let R := expectedIntervalOverlap p w m N hm x hf m N le_rfl hm le_rfl
    ∃ s ∈ (polymerMeasure p w m N hm x hf).support, R ≤ r s ∧ (r s) ^ 2 ≤ R := by
  intro r R
  obtain ⟨s, hs, hl⟩ := exists_mem_support_expectedIntervalOverlap_le_conditionalOverlap
    p w m N hm x hf m N le_rfl hm le_rfl
  exact ⟨s, hs, hl, conditionalOverlap_sq_le_expectedIntervalOverlap
    p w m N hm x hf m N le_rfl hm le_rfl s⟩
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem exists_mem_support_expectedIntervalOverlap_le_conditionalOverlap : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N hmN x ≠ ∞)
    (a b : ℕ) (hma : m ≤ a) (hab : a ≤ b) (hbN : b ≤ N),
  let r := conditionalOverlap p w m N hmN x hFinite a b hma hab hbN
  let R := expectedIntervalOverlap p w m N hmN x hFinite a b hma hab hbN
  let μ := polymerMeasure p w m N hmN x hFinite
  ∃ s ∈ μ.support, R ≤ r s
)
```

## Related results

- [Definition 5.13 · Expected overlap on a time interval](../results/DirectedPolymer.expectedIntervalOverlap.md) · Free energy and critical points
- [Theorem 5.19 · Interval overlap of two independent polymer paths](../results/DirectedPolymer.expectedIntervalOverlap_eq_two_independent_polymer_paths.md) · Free energy and critical points
- [Definition 5.12 · Overlap with a fixed path](../results/DirectedPolymer.conditionalOverlap.md) · Free energy and critical points
- [Theorem 6.10 · Conditional overlap bound for a fixed path](../results/DirectedPolymer.conditionalOverlap_sq_le_expectedIntervalOverlap.md) · Visits and overlap
- [Theorem 6.11 · Expected interval overlap via maximal conditional overlap](../results/DirectedPolymer.expectedIntervalOverlap_bounds_by_iSup_conditionalOverlap.md) · Visits and overlap

## Cite this result

[DP, Theorem 6.2] · `\cite[Theorem~6.2]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 6.2 in the bibliography](../bibliography.html?q=6.2)

- [Sourav Chatterjee · Proposition 1.4 (Cha19)](../bibliography.html#Cha19-r1)
- [Path Overlap submission · Theorem 1.3 (MS)](../bibliography.html#PO-Theorem-1-3)

A path attaining at least the mean exists by averaging over the support. This does not require a path attaining the supremum.

Li, Sun, Wei and Zhang, submission copy, The identity after (2.2), p. 7, and Theorem 1.3, p. 5. Averaging supplies a path for an individual interval. Its choice can depend on the interval. In Theorem 1.3 one selected favorite path must work across all eligible intervals for the sampled path.

**Deterministic overlap comparison** · Sourav Chatterjee · [Proof of the Path Localization Conjecture for Directed Polymers](https://doi.org/10.1007/s00220-019-03533-1) · [Communications in Mathematical Physics 370(2) (2019), 703–717](https://doi.org/10.1007/s00220-019-03533-1) · Published text · [arXiv 1806.04220v2](https://arxiv.org/pdf/1806.04220v2)

Published version · Definition 1.1 and (1.1), p. 704, Proposition 1.4, p. 705, proof pp. 707–708 · arXiv 1806.04220v2 · Definition 1.1, (1.1) and Proposition 1.4, p. 2, proof p. 6 · The proposition concerns a probability law on paths. The disorder assumptions for Theorem 1.5 play no role.

Averaging the conditional overlap gives the expected overlap. If every path of positive probability gave strictly less, its countable weighted average would be strictly less as well. This yields a witness without asserting that a supremum is attained.

**Source status** · The comparison uses the submission copy checked on 29 December 2026. Page numbers may change in the posted paper.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**S. Chatterjee**. Proof of the Path Localization Conjecture for Directed Polymers. Communications in Mathematical Physics 370 · Definition 1.1 and (1.1), p. 704 · Proposition 1.4, p. 705, proof pp. 707–708 · Lemmas 2.5–2.7, pp. 711–713. Passage checked. Chatterjee compares the overlap of two independent paths with the best fixed target for a law on finite nearest-neighbor paths. The library also handles countable path spaces and shorter observation intervals. The derivative in the proof of Lemma 2.6 concerns a visit probability. The library treats fixed bounded observables and the logarithm of the partition function separately.

- Sourav Chatterjee · [Proof of the Path Localization Conjecture for Directed Polymers](https://doi.org/10.1007/s00220-019-03533-1) · [Communications in Mathematical Physics 370(2) (2019), 703–717](https://doi.org/10.1007/s00220-019-03533-1) · [arXiv 1806.04220v2](https://arxiv.org/pdf/1806.04220v2) · [Passage](https://doi.org/10.1007/s00220-019-03533-1)

## Proof idea

Average the conditional overlap over the polymer law. If every path of positive probability had conditional overlap strictly below this average, the weighted sum would also be strictly below it.

## Lean implementation

These definitions and proofs extend the library’s finite-volume path construction and visit identities.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/overlap.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.exists_mem_support_expectedIntervalOverlap_le_conditionalOverlap.json)
