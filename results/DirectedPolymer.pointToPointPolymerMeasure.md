# Definition 6.7 · Polymer bridge between two specified sites

[Numbered index](../numbers.html#n6.7) · [DP, Definition 6.7]

Reader’s guide · Visits and overlap · definition · Source checks of 25 December 2026

```lean
import DirectedPolymer.LocalizationAndBridges
#check DirectedPolymer.pointToPointPolymerMeasure
```

[Dependency map](../maps/DirectedPolymer.pointToPointPolymerMeasure.html) · [Text](../maps/DirectedPolymer.pointToPointPolymerMeasure.md) · [Data](../maps/DirectedPolymer.pointToPointPolymerMeasure.json)

## Mathematical statement

**Assumptions**

Fix positive site weights, times m ≤ n and two sites. Assume the point-to-point mass between the specified endpoints is positive and finite.

The point-to-point polymer measure normalizes path weights for paths ending at a specified site. The restricted mass must be positive and finite. The unrestricted mass can be infinite.

## Setting and notation

- For times m ≤ n, a path starting at x at time m collects the weights of its arrivals at times m + 1 through n. A free endpoint means summing over all terminal sites.
- For a fixed terminal time N, the visit probability at a time j ≤ N uses the polymer law up to N. An interval from a to b includes both endpoints.

## Scope

- This law fixes both endpoints. A zero mass cannot be normalized.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.LocalizationAndBridges.D1

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.LocalizationAndBridges
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
noncomputable def pointToPointPolymerMeasure {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m ≤ n) (x y : LatticeSite d)
    (hPos : 0 < pointToPointPartitionFunction p w m n hmn x y)
    (hFinite : pointToPointPartitionFunction p w m n hmn x y ≠ ∞) :
    PMF (PathIncrements d (n - m)) :=
  PMF.normalize (fun a : PathIncrements d (n - m) =>
    if pathPosition m n x a ⟨n, hmn, le_rfl⟩ = y then
      unnormalizedPolymerWeight p w m n hmn x a else 0)
    (ne_of_gt hPos) hFinite
```

## Related results

- [Definition 5.12 · Overlap with a fixed path](../results/DirectedPolymer.conditionalOverlap.md) · Free energy and critical points
- [Definition 5.13 · Expected overlap on a time interval](../results/DirectedPolymer.expectedIntervalOverlap.md) · Free energy and critical points
- [Theorem 5.19 · Interval overlap of two independent polymer paths](../results/DirectedPolymer.expectedIntervalOverlap_eq_two_independent_polymer_paths.md) · Free energy and critical points
- [Definition 6.8 · Increments of a path segment](../results/DirectedPolymer.pathSegmentIncrements.md) · Visits and overlap

## Cite this result

[DP, Definition 6.7] · `\cite[Definition~6.7]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Definition 6.7 in the bibliography](../bibliography.html?q=6.7)

- [Christopher Janjigian, Firas Rassoul-Agha · §2.2, p. 782, and Lemma 3.11, p. 788 (JR20a)](../bibliography.html#JR20a-sa)
- [Christopher Janjigian, Firas Rassoul-Agha · §2, (2.1)–(2.3), p. 674 (JR20b)](../bibliography.html#JR20b-sa)

A bridge fixes its endpoint. The increment segment is a path on a subinterval. The up-right models supply a comparison for the conditional law, while the library retains general step probabilities.

**Earlier argument** · Christopher Janjigian, Firas Rassoul-Agha · [Busemann functions and Gibbs measures in directed polymer models on ℤ²](https://doi.org/10.1214/19-AOP1375) · [The Annals of Probability 48(2) (2020), 778–816](https://doi.org/10.1214/19-AOP1375) · [Article text](https://www.math.utah.edu/~firas/Papers/DLR.pdf#page=11) · [arXiv 1810.03580v3](https://arxiv.org/pdf/1810.03580v3)

Published version · §2.2, p. 782, and Lemma 3.11, p. 788 · arXiv 1810.03580v3 · Lemma 3.11, p. 12, proof on p. 47 · The journal gives the statement. See Appendix C of the preprint for the telescoping proof.

These up-right paths weight the departure and omit the last site. For fixed endpoints, switching to arrivals changes every weight by the same factor. It cancels in the bridge. This does not justify the same switch for a free endpoint.

**Convention** · Christopher Janjigian, Firas Rassoul-Agha · [Uniqueness and Ergodicity of Stationary Directed Polymers on ℤ²](https://doi.org/10.1007/s10955-020-02541-z) · [Journal of Statistical Physics 179(3) (2020), 672–689](https://doi.org/10.1007/s10955-020-02541-z) · [Article text](https://www.math.utah.edu/~firas/Papers/UniqErgodPolymer.pdf#page=3) · [arXiv 1812.08864v2](https://arxiv.org/pdf/1812.08864v2)

Published version · §2, (2.1)–(2.3), p. 674 · arXiv 1812.08864v2 · (2.1)–(2.2) and backward Markov description, pp. 2–3 · The published display (2.3) specifies the backward transition.

The up-right paths weight each arrival, including the last. In the backward transition the weight is at the current site. The library includes the reference step probabilities explicitly.

## Other comparisons for the topic

Convention. Compare the settings before attributing a full Lean statement to a cited work.

**S. Chatterjee**. Proof of the Path Localization Conjecture for Directed Polymers. Communications in Mathematical Physics 370 · Definition 1.1 and (1.1), p. 704 · Proposition 1.4, p. 705, proof pp. 707–708 · Lemmas 2.5–2.7, pp. 711–713. Passage checked. Chatterjee compares the overlap of two independent paths with the best fixed target for a law on finite nearest-neighbor paths. The library also handles countable path spaces and shorter observation intervals. The derivative in the proof of Lemma 2.6 concerns a visit probability. The library treats fixed bounded observables and the logarithm of the partition function separately.

- Sourav Chatterjee · [Proof of the Path Localization Conjecture for Directed Polymers](https://doi.org/10.1007/s00220-019-03533-1) · [Communications in Mathematical Physics 370(2) (2019), 703–717](https://doi.org/10.1007/s00220-019-03533-1) · [arXiv 1806.04220v2](https://arxiv.org/pdf/1806.04220v2) · [Passage](https://doi.org/10.1007/s00220-019-03533-1)

## Lean implementation

These definitions and proofs extend the library’s finite-volume path construction and visit identities.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/overlap.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.pointToPointPolymerMeasure.json)
