# Theorem 6.11 · Expected interval overlap via maximal conditional overlap

[Numbered index](../numbers.html#n6.11) · [DP, Theorem 6.11]

Reader’s guide · Visits and overlap · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.LocalizationAndBridges
#check DirectedPolymer.expectedIntervalOverlap_bounds_by_iSup_conditionalOverlap
```

[Dependency map](../maps/DirectedPolymer.expectedIntervalOverlap_bounds_by_iSup_conditionalOverlap.html) · [Text](../maps/DirectedPolymer.expectedIntervalOverlap_bounds_by_iSup_conditionalOverlap.md) · [Data](../maps/DirectedPolymer.expectedIntervalOverlap_bounds_by_iSup_conditionalOverlap.json)

## Mathematical statement

**Assumptions**

Take positive site weights and a finite free partition function from (m,x) to time N. Choose m ≤ a ≤ b ≤ N. Both endpoints of the observation interval count.

Let M be the supremum of conditional overlaps over paths of positive polymer probability. With the interval and environment fixed, the expected interval overlap lies between M² and M.

## Comparison with the literature

**Different setting**

Chatterjee compares with a best target path. Taking the supremum over paths of positive probability gives the interval comparison for a countable law without assuming a maximizer.

[Chatterjee (2019) · Proposition 1.4](https://doi.org/10.1007/s00220-019-03533-1)

Chatterjee compares the overlap with the best deterministic target. For the stated interval and fixed environment the library takes a supremum over paths of positive probability. This works for countable support without an assumption that the supremum is attained.

[Compare by topic](../comparisons.html#n6.11)

## Setting and notation

- For times m ≤ n, a path starting at x at time m collects the weights of its arrivals at times m + 1 through n. A free endpoint means summing over all terminal sites.
- For a fixed terminal time N, the visit probability at a time j ≤ N uses the polymer law up to N. An interval from a to b includes both endpoints.

## Scope

- Take the supremum over paths of positive probability, with the terminal time and observation interval fixed.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.LocalizationAndBridges.L3

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.LocalizationAndBridges
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem expectedIntervalOverlap_bounds_by_iSup_conditionalOverlap : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N hmN x ≠ ∞)
    (a b : ℕ) (hma : m ≤ a) (hab : a ≤ b) (hbN : b ≤ N),
  let r := conditionalOverlap p w m N hmN x hFinite a b hma hab hbN
  let R := expectedIntervalOverlap p w m N hmN x hFinite a b hma hab hbN
  let μ := polymerMeasure p w m N hmN x hFinite
  (⨆ s : μ.support, r s.val) ^ 2 ≤ R ∧ R ≤ (⨆ s : μ.support, r s.val)
)
```

## Related results

- [Definition 5.12 · Overlap with a fixed path](../results/DirectedPolymer.conditionalOverlap.md) · Free energy and critical points
- [Definition 5.13 · Expected overlap on a time interval](../results/DirectedPolymer.expectedIntervalOverlap.md) · Free energy and critical points
- [Theorem 5.19 · Interval overlap of two independent polymer paths](../results/DirectedPolymer.expectedIntervalOverlap_eq_two_independent_polymer_paths.md) · Free energy and critical points
- [Theorem 6.2 · Existence of a path with at least average overlap](../results/DirectedPolymer.exists_mem_support_expectedIntervalOverlap_le_conditionalOverlap.md) · Visits and overlap

## Cite this result

[DP, Theorem 6.11] · `\cite[Theorem~6.11]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

### Citing the comparison

We use the comparison with a supremum over the support of a countable path law [DP, Theorem 6.11]. Compare Chatterjee (2019, Proposition 1.4).

~~~tex
We use the comparison with a supremum over the support of a countable path law~\cite[Theorem~6.11]{DirectedPolymer010}. Compare Chatterjee~\cite[Proposition 1.4]{Chatterjee2019}.
~~~

[Paper and library BibTeX](../citations/theorem-6.11.bib)

## Mathematical sources

[Find Theorem 6.11 in the bibliography](../bibliography.html?q=6.11)

- [Sourav Chatterjee · Proposition 1.4 (Cha19)](../bibliography.html#Cha19-r1)

Chatterjee compares overlap with the best deterministic target. Here the path law can be countable and the observation times form the specified finite family. Taking a supremum requires no prior existence of a maximizer.

**Deterministic overlap comparison** · Sourav Chatterjee · [Proof of the Path Localization Conjecture for Directed Polymers](https://doi.org/10.1007/s00220-019-03533-1) · [Communications in Mathematical Physics 370(2) (2019), 703–717](https://doi.org/10.1007/s00220-019-03533-1) · Published text · [arXiv 1806.04220v2](https://arxiv.org/pdf/1806.04220v2)

Published version · Definition 1.1 and (1.1), p. 704, Proposition 1.4, p. 705, proof pp. 707–708 · arXiv 1806.04220v2 · Definition 1.1, (1.1) and Proposition 1.4, p. 2, proof p. 6 · The proposition concerns a probability law on paths. The disorder assumptions for Theorem 1.5 play no role.

Take the supremum over paths of positive probability. The upper bound on this supremum follows path by path. The other inequality follows by averaging. Both bounds hold for the given interval in a fixed environment.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**S. Chatterjee**. Proof of the Path Localization Conjecture for Directed Polymers. Communications in Mathematical Physics 370 · Definition 1.1 and (1.1), p. 704 · Proposition 1.4, p. 705, proof pp. 707–708 · Lemmas 2.5–2.7, pp. 711–713. Passage checked. Chatterjee compares the overlap of two independent paths with the best fixed target for a law on finite nearest-neighbor paths. The library also handles countable path spaces and shorter observation intervals. The derivative in the proof of Lemma 2.6 concerns a visit probability. The library treats fixed bounded observables and the logarithm of the partition function separately.

- Sourav Chatterjee · [Proof of the Path Localization Conjecture for Directed Polymers](https://doi.org/10.1007/s00220-019-03533-1) · [Communications in Mathematical Physics 370(2) (2019), 703–717](https://doi.org/10.1007/s00220-019-03533-1) · [arXiv 1806.04220v2](https://arxiv.org/pdf/1806.04220v2) · [Passage](https://doi.org/10.1007/s00220-019-03533-1)

## Proof idea

The fixed-path bound controls the square of the supremum. In the other direction, the average conditional overlap cannot exceed its supremum over paths of positive probability.

## Lean implementation

These definitions and proofs extend the library’s finite-volume path construction and visit identities.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/overlap.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.expectedIntervalOverlap_bounds_by_iSup_conditionalOverlap.json)
