# Theorem 5.19 · Interval overlap of two independent polymer paths

[Numbered index](../numbers.html#n5.19) · [DP, Theorem 5.19]

Reader’s guide · Free energy and critical points · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.FiniteVolume.Overlaps
#check DirectedPolymer.expectedIntervalOverlap_eq_two_independent_polymer_paths
```

[Dependency map](../maps/DirectedPolymer.expectedIntervalOverlap_eq_two_independent_polymer_paths.html) · [Text](../maps/DirectedPolymer.expectedIntervalOverlap_eq_two_independent_polymer_paths.md) · [Data](../maps/DirectedPolymer.expectedIntervalOverlap_eq_two_independent_polymer_paths.json)

## Mathematical statement

**Assumptions**

Keep a fixed field of positive weights and a finite free partition function from m to N. Observe the inclusive interval from a through b with m ≤ a ≤ b ≤ N.

Independently sample two paths under the same polymer law in the fixed environment. Their expected fraction of meetings over the interval equals the average over time of the sums of squared visit probabilities.

## Comparison with the literature

**Deduction · Manuscript comparison**

Keep the terminal time fixed while varying the observation interval. Independence under the same polymer law gives the sum of squared visit probabilities.

**Outstanding reference question**

- Check the numbering and pages against the posted arXiv version when it appears.

[Compare by topic](../comparisons.html#n5.19)

## Setting and notation

- For times m ≤ n, a path starting at x at time m collects the weights of its arrivals at times m + 1 through n. A free endpoint means summing over all terminal sites.
- For a fixed terminal time N, the visit probability at a time j ≤ N uses the polymer law up to N. An interval from a to b includes both endpoints.

## Scope

- The terminal time N stays fixed even when b is earlier. The expectation is over the two paths in the same environment.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.GibbsOverlap.TwoPathOverlap

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.FiniteVolume.Overlaps
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem expectedIntervalOverlap_eq_two_independent_polymer_paths : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N hmN x ≠ ∞),
  ∀ (a b : ℕ) (hma : m ≤ a) (hab : a ≤ b) (hbN : b ≤ N),
    expectedIntervalOverlap p w m N hmN x hFinite a b hma hab hbN =
      (∑' s : PathIncrements d (N - m),
        ∑' t : PathIncrements d (N - m),
          (polymerMeasure p w m N hmN x hFinite s).toReal *
            (polymerMeasure p w m N hmN x hFinite t).toReal *
            ((∑ k : ↥(Finset.Icc a b),
              if pathPosition m N x s
                  ⟨k.val, hma.trans (Finset.mem_Icc.mp k.property).1,
                    (Finset.mem_Icc.mp k.property).2.trans hbN⟩ =
                pathPosition m N x t
                  ⟨k.val, hma.trans (Finset.mem_Icc.mp k.property).1,
                    (Finset.mem_Icc.mp k.property).2.trans hbN⟩
              then (1 : ℝ) else 0) /
                ((Finset.Icc a b).card : ℝ)))
)
```

## Related results

- [Theorem 6.2 · Existence of a path with at least average overlap](../results/DirectedPolymer.exists_mem_support_expectedIntervalOverlap_le_conditionalOverlap.md) · Visits and overlap
- [Theorem 6.1 · Predictive and endpoint overlap at successive times](../results/DirectedPolymer.predictiveEndpointOverlap_comparison_with_endpointOverlap.md) · Visits and overlap
- [Theorem 6.10 · Conditional overlap bound for a fixed path](../results/DirectedPolymer.conditionalOverlap_sq_le_expectedIntervalOverlap.md) · Visits and overlap
- [Definition 5.13 · Expected overlap on a time interval](../results/DirectedPolymer.expectedIntervalOverlap.md) · Free energy and critical points
- [Theorem 1.2 · Endpoint distribution of a finite polymer](../results/DirectedPolymer.polymerMeasure_endpoint_probability.md) · Paths and partition functions
- [Theorem 1.30 · Squared derivatives of the log partition function and expected interval overlap](../results/DirectedPolymer.sum_sq_deriv_log_pointToPlane_eq_expectedIntervalOverlap.md) · Paths and partition functions
- [Theorem 5.18 · Averaging the conditional overlap](../results/DirectedPolymer.tsum_polymerMeasure_mul_conditionalOverlap_eq_expectedIntervalOverlap.md) · Free energy and critical points

## Cite this result

[DP, Theorem 5.19] · `\cite[Theorem~5.19]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 5.19 in the bibliography](../bibliography.html?q=5.19)

- [Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · (2.1), p. 1092, (3.5)–(3.6), p. 1096, and proof of Lemma 3.3, display after (3.22), p. 1098 (CSZ20)](../bibliography.html#CSZ20-sd)
- [Philippe Carmona, Yueyun Hu · Proof of Theorem 1.5, after (4.3), pp. 443–444 (CH02)](../bibliography.html#CH02-sb)
- [Sourav Chatterjee · Definition 1.1 and (1.1), p. 704, proof of Proposition 1.4, pp. 707–708, and §2, p. 711 (Cha19)](../bibliography.html#Cha19-sf)
- [Path Overlap submission · The display and identity in (1.11), p. 3 (MS)](../bibliography.html#ms-ref-5-19)

Compare Chatterjee’s path overlap and the intersection calculation of Caravenna, Sun and Zygouras. Keep the terminal time fixed as the observation interval varies. The mean matching probability at one time is the sum of squared visit probabilities at that time.

Li, Sun, Wei and Zhang, submission copy, The display and identity in (1.11), p. 3. Two paths are sampled independently under the same polymer law. The full interval of a polymer of length N contains N observation times, beginning at time one.

**Overlap at fixed horizon** · Sourav Chatterjee · [Proof of the Path Localization Conjecture for Directed Polymers](https://doi.org/10.1007/s00220-019-03533-1) · [Communications in Mathematical Physics 370(2) (2019), 703–717](https://doi.org/10.1007/s00220-019-03533-1) · Published text · [arXiv 1806.04220v2](https://arxiv.org/pdf/1806.04220v2)

Published version · Definition 1.1 and (1.1), p. 704, proof of Proposition 1.4, pp. 707–708, and §2, p. 711 · arXiv 1806.04220v2 · Definition 1.1 and (1.1), p. 2, proof of Proposition 1.4, p. 6, and §2, p. 9 · The paper uses every arrival time and omits the starting point.

Independence here means two independent draws from the same path law with the environment fixed. Summing their probabilities of a common site gives the squared visit probabilities. The observation interval can vary while the terminal time stays fixed.

**Two paths in one environment** · Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [The two-dimensional KPZ equation in the entire subcritical regime](https://doi.org/10.1214/19-aop1383) · [The Annals of Probability 48(3) (2020), 1086–1127](https://doi.org/10.1214/19-aop1383) · Published text · [arXiv 1812.03911v3](https://arxiv.org/pdf/1812.03911v3)

Published version · (2.1), p. 1092, (3.5)–(3.6), p. 1096, and proof of Lemma 3.3, display after (3.22), p. 1098 · arXiv 1812.03911v3 · (2.1), p. 7, (3.5)–(3.6), p. 11, and proof of Lemma 3.3, display after (3.22), p. 14 · The calculation is unnumbered in both versions. Equation (3.22) itself bounds a probability.

For two independent paths under the same polymer law the probability of meeting at a time is the sum of squared visit probabilities. The paper uses a count on the active set. The library takes the expected fraction over an interval and keeps the environment and terminal time fixed.

**Earlier comparison for Gaussian disorder** · Philippe Carmona, Yueyun Hu · [On the partition function of a directed polymer in a Gaussian random environment](https://doi.org/10.1007/s004400200213) · [Probability Theory and Related Fields 124(3) (2002), 431–457](https://doi.org/10.1007/s004400200213) · [Article text](https://link.springer.com/content/pdf/10.1007/s004400200213.pdf#page=13)

Proof of Theorem 1.5, after (4.3), pp. 443–444

Carmona and Hu bound a change of environment by Cauchy–Schwarz using the expected meeting count of two paths. The squared visit probabilities enter this bound over the whole duration. The derivative identity on a chosen interval requires a separate calculation.

**Source status** · The comparison uses the submission copy checked on 29 December 2026. Page numbers may change in the posted paper.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**S. Chatterjee**. Proof of the Path Localization Conjecture for Directed Polymers. Communications in Mathematical Physics 370 · Definition 1.1 and (1.1), p. 704 · Proposition 1.4, p. 705, proof pp. 707–708 · Lemmas 2.5–2.7, pp. 711–713. Passage checked. Chatterjee compares the overlap of two independent paths with the best fixed target for a law on finite nearest-neighbor paths. The library also handles countable path spaces and shorter observation intervals. The derivative in the proof of Lemma 2.6 concerns a visit probability. The library treats fixed bounded observables and the logarithm of the partition function separately.

- Sourav Chatterjee · [Proof of the Path Localization Conjecture for Directed Polymers](https://doi.org/10.1007/s00220-019-03533-1) · [Communications in Mathematical Physics 370(2) (2019), 703–717](https://doi.org/10.1007/s00220-019-03533-1) · [arXiv 1806.04220v2](https://arxiv.org/pdf/1806.04220v2) · [Passage](https://doi.org/10.1007/s00220-019-03533-1)

**F. Caravenna, R. Sun and N. Zygouras**. The two-dimensional KPZ equation in the entire subcritical regime. (1.21)–(1.22), p. 1091 · (2.1), p. 1092 · (3.5)–(3.6), p. 1096 · proof of Lemma 3.3, display after (3.22), p. 1098. Passage checked. Caravenna, Sun and Zygouras count meetings at the sites where disorder acts. To observe only part of a path under the full law, keep every weight and select the gradient components in the interval. The squared gradient sum gives the expected meeting count times the square of the inverse temperature. Divide the count by the number of times to obtain the expected fraction.

- Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [The two-dimensional KPZ equation in the entire subcritical regime](https://doi.org/10.1214/19-aop1383) · [The Annals of Probability 48(3) (2020), 1086–1127](https://doi.org/10.1214/19-aop1383) · [arXiv 1812.03911v3](https://arxiv.org/pdf/1812.03911v3) · [Passage](https://doi.org/10.1214/19-aop1383)

## Proof idea

First average over the second path with the first path fixed. This gives the conditional overlap. Averaging over the first path then gives the sum of squared visit probabilities averaged over time.

## Lean implementation

The library treats countable sums of visit probabilities. The companion used finite visit sums.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/free-energy.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.expectedIntervalOverlap_eq_two_independent_polymer_paths.json)
