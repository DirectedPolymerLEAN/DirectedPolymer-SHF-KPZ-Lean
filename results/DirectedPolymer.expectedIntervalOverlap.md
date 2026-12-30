# Definition 5.13 · Expected overlap on a time interval

[Numbered index](../numbers.html#n5.13) · [DP, Definition 5.13]

Reader’s guide · Free energy and critical points · definition · Source checks of 25 December 2026

```lean
import DirectedPolymer.FiniteVolume.Overlaps
#check DirectedPolymer.expectedIntervalOverlap
```

[Dependency map](../maps/DirectedPolymer.expectedIntervalOverlap.html) · [Text](../maps/DirectedPolymer.expectedIntervalOverlap.md) · [Data](../maps/DirectedPolymer.expectedIntervalOverlap.json)

## Mathematical statement

**Assumptions**

Keep a fixed field of positive weights and a finite free partition function from m to N. Observe the inclusive interval from a through b with m ≤ a ≤ b ≤ N.

At each time from a through b, sum the squares of the polymer visit probabilities over all sites. Average those sums over the b − a + 1 times. The environment and the terminal time N stay fixed.

## Setting and notation

- For times m ≤ n, a path starting at x at time m collects the weights of its arrivals at times m + 1 through n. A free endpoint means summing over all terminal sites.
- For a fixed terminal time N, the visit probability at a time j ≤ N uses the polymer law up to N. An interval from a to b includes both endpoints.

## Scope

- The law still has terminal time N even if b is earlier. The mean is over paths in the same environment.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.FiniteVolume.ExpectedIntervalOverlap

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.FiniteVolume.Overlaps
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
noncomputable def expectedIntervalOverlap {d : ℕ+}
    (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N hmN x ≠ ∞)
    (a b : ℕ) (hma : m ≤ a) (_hab : a ≤ b) (hbN : b ≤ N) : ℝ :=
  (∑ k : ↥(Finset.Icc a b),
    ∑' y : LatticeSite d,
      (polymerVisitProbability p w m N hmN x hFinite
        ⟨k.val, hma.trans (Finset.mem_Icc.mp k.property).1,
          (Finset.mem_Icc.mp k.property).2.trans hbN⟩ y) ^ 2) /
    ((Finset.Icc a b).card : ℝ)
```

## Related results

- [Theorem 6.2 · Existence of a path with at least average overlap](../results/DirectedPolymer.exists_mem_support_expectedIntervalOverlap_le_conditionalOverlap.md) · Visits and overlap
- [Theorem 6.10 · Conditional overlap bound for a fixed path](../results/DirectedPolymer.conditionalOverlap_sq_le_expectedIntervalOverlap.md) · Visits and overlap
- [Theorem 5.19 · Interval overlap of two independent polymer paths](../results/DirectedPolymer.expectedIntervalOverlap_eq_two_independent_polymer_paths.md) · Free energy and critical points
- [Theorem 6.1 · Predictive and endpoint overlap at successive times](../results/DirectedPolymer.predictiveEndpointOverlap_comparison_with_endpointOverlap.md) · Visits and overlap
- [Theorem 1.2 · Endpoint distribution of a finite polymer](../results/DirectedPolymer.polymerMeasure_endpoint_probability.md) · Paths and partition functions
- [Theorem 1.30 · Squared derivatives of the log partition function and expected interval overlap](../results/DirectedPolymer.sum_sq_deriv_log_pointToPlane_eq_expectedIntervalOverlap.md) · Paths and partition functions
- [Definition 5.12 · Overlap with a fixed path](../results/DirectedPolymer.conditionalOverlap.md) · Free energy and critical points
- [Theorem 5.14 · Normalization of visit probabilities](../results/DirectedPolymer.polymerVisitProbability_normalization_and_bounds.md) · Free energy and critical points
- [Theorem 14.6 · Vanishing expected full-path overlap in weak disorder](../results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_weakDisorder.md) · Delocalization and removal of a layer
- [Theorem 13.3 · Expected full-path overlap of order 1/N for a polymer of length N](../results/DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds.md) · Spatial covariance and meetings of two paths
- [Theorem 15.14 · Normalized finite-volume free energy as an overlap integral for Gaussian disorder](../results/DirectedPolymer.neg_normalizedFiniteFreeEnergy_eq_integral_overlap_gaussian.md) · Site weights, Gaussian disorder and concentration

## Cite this result

[DP, Definition 5.13] · `\cite[Definition~5.13]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Definition 5.13 in the bibliography](../bibliography.html?q=5.13)

- [Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · (2.1), p. 1092, (3.5)–(3.6), p. 1096, and proof of Lemma 3.3, display after (3.22), p. 1098 (CSZ20)](../bibliography.html#CSZ20-sd)
- [Sourav Chatterjee · Definition 1.1 and (1.1), p. 704, proof of Proposition 1.4, pp. 707–708, and §2, p. 711 (Cha19)](../bibliography.html#Cha19-sf)
- [Path Overlap submission · Equation (1.11), p. 3 (MS)](../bibliography.html#ms-ref-5-13)

Compare Chatterjee’s path overlap and the intersection calculation of Caravenna, Sun and Zygouras. Keep the terminal time fixed as the observation interval varies. The mean matching probability at one time is the sum of squared visit probabilities at that time.

Li, Sun, Wei and Zhang, submission copy, Equation (1.11), p. 3. In a fixed environment the time average of the sums of squared visit probabilities is the expected overlap of two independent polymer paths. Averaging over disorder is a separate operation.

**Overlap at fixed horizon** · Sourav Chatterjee · [Proof of the Path Localization Conjecture for Directed Polymers](https://doi.org/10.1007/s00220-019-03533-1) · [Communications in Mathematical Physics 370(2) (2019), 703–717](https://doi.org/10.1007/s00220-019-03533-1) · Published text · [arXiv 1806.04220v2](https://arxiv.org/pdf/1806.04220v2)

Published version · Definition 1.1 and (1.1), p. 704, proof of Proposition 1.4, pp. 707–708, and §2, p. 711 · arXiv 1806.04220v2 · Definition 1.1 and (1.1), p. 2, proof of Proposition 1.4, p. 6, and §2, p. 9 · The paper uses every arrival time and omits the starting point.

The source takes the expected fraction of matches of two independent paths from a single law. The library uses the equivalent average of squared visit probabilities over the chosen interval.

**Two paths in one environment** · Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [The two-dimensional KPZ equation in the entire subcritical regime](https://doi.org/10.1214/19-aop1383) · [The Annals of Probability 48(3) (2020), 1086–1127](https://doi.org/10.1214/19-aop1383) · Published text · [arXiv 1812.03911v3](https://arxiv.org/pdf/1812.03911v3)

Published version · (2.1), p. 1092, (3.5)–(3.6), p. 1096, and proof of Lemma 3.3, display after (3.22), p. 1098 · arXiv 1812.03911v3 · (2.1), p. 7, (3.5)–(3.6), p. 11, and proof of Lemma 3.3, display after (3.22), p. 14 · The calculation is unnumbered in both versions. Equation (3.22) itself bounds a probability.

The paper counts meetings at sites where disorder acts. For an interval under a fixed polymer law, leave all path weights in place, sum the squared visit probabilities over sites at each selected time, then average over those times. The starting time can be included in this average.

**Source status** · The comparison uses the submission copy checked on 29 December 2026. Page numbers may change in the posted paper.

## Other comparisons for the topic

Convention. Compare the settings before attributing a full Lean statement to a cited work.

**S. Chatterjee**. Proof of the Path Localization Conjecture for Directed Polymers. Communications in Mathematical Physics 370 · Definition 1.1 and (1.1), p. 704 · Proposition 1.4, p. 705, proof pp. 707–708 · Lemmas 2.5–2.7, pp. 711–713. Passage checked. Chatterjee compares the overlap of two independent paths with the best fixed target for a law on finite nearest-neighbor paths. The library also handles countable path spaces and shorter observation intervals. The derivative in the proof of Lemma 2.6 concerns a visit probability. The library treats fixed bounded observables and the logarithm of the partition function separately.

- Sourav Chatterjee · [Proof of the Path Localization Conjecture for Directed Polymers](https://doi.org/10.1007/s00220-019-03533-1) · [Communications in Mathematical Physics 370(2) (2019), 703–717](https://doi.org/10.1007/s00220-019-03533-1) · [arXiv 1806.04220v2](https://arxiv.org/pdf/1806.04220v2) · [Passage](https://doi.org/10.1007/s00220-019-03533-1)

**F. Caravenna, R. Sun and N. Zygouras**. The two-dimensional KPZ equation in the entire subcritical regime. (1.21)–(1.22), p. 1091 · (2.1), p. 1092 · (3.5)–(3.6), p. 1096 · proof of Lemma 3.3, display after (3.22), p. 1098. Passage checked. Caravenna, Sun and Zygouras count meetings at the sites where disorder acts. To observe only part of a path under the full law, keep every weight and select the gradient components in the interval. The squared gradient sum gives the expected meeting count times the square of the inverse temperature. Divide the count by the number of times to obtain the expected fraction.

- Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [The two-dimensional KPZ equation in the entire subcritical regime](https://doi.org/10.1214/19-aop1383) · [The Annals of Probability 48(3) (2020), 1086–1127](https://doi.org/10.1214/19-aop1383) · [arXiv 1812.03911v3](https://arxiv.org/pdf/1812.03911v3) · [Passage](https://doi.org/10.1214/19-aop1383)

## Lean implementation

The library treats countable sums of visit probabilities. The companion used finite visit sums.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/free-energy.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.expectedIntervalOverlap.json)
