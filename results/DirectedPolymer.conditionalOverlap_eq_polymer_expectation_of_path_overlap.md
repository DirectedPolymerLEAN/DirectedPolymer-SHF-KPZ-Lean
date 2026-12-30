# Theorem 5.17 · Conditional overlap as an expected fraction of meetings

[Numbered index](../numbers.html#n5.17) · [DP, Theorem 5.17]

Reader’s guide · Free energy and critical points · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.FiniteVolume.Overlaps
#check DirectedPolymer.conditionalOverlap_eq_polymer_expectation_of_path_overlap
```

[Dependency map](../maps/DirectedPolymer.conditionalOverlap_eq_polymer_expectation_of_path_overlap.html) · [Text](../maps/DirectedPolymer.conditionalOverlap_eq_polymer_expectation_of_path_overlap.md) · [Data](../maps/DirectedPolymer.conditionalOverlap_eq_polymer_expectation_of_path_overlap.json)

## Mathematical statement

**Assumptions**

Keep a fixed field of positive weights and a finite free partition function from m to N. Observe the inclusive interval from a through b with m ≤ a ≤ b ≤ N.

For a fixed path, sample a second path from the polymer law. The expected fraction of times at which the two paths meet from a through b equals the conditional overlap of the fixed path.

## Comparison with the literature

**Deduction · Manuscript comparison**

Keep the terminal time fixed while varying the observation interval. Independence under the same polymer law gives the sum of squared visit probabilities.

**Outstanding reference question**

- Check the numbering and pages against the posted arXiv version when it appears.

[Compare by topic](../comparisons.html#n5.17)

## Setting and notation

- For times m ≤ n, a path starting at x at time m collects the weights of its arrivals at times m + 1 through n. A free endpoint means summing over all terminal sites.
- For a fixed terminal time N, the visit probability at a time j ≤ N uses the polymer law up to N. An interval from a to b includes both endpoints.

## Scope

- The law still has terminal time N even if b is earlier. The mean is over paths in the same environment.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.GibbsOverlap.ConditionalExpectation

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.FiniteVolume.Overlaps
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem conditionalOverlap_eq_polymer_expectation_of_path_overlap : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N hmN x ≠ ∞),
  ∀ (a b : ℕ) (hma : m ≤ a) (hab : a ≤ b) (hbN : b ≤ N),
  ∀ s : PathIncrements d (N - m),
    Summable (fun t : PathIncrements d (N - m) =>
      (polymerMeasure p w m N hmN x hFinite t).toReal *
        ((∑ k : ↥(Finset.Icc a b),
          if pathPosition m N x s
              ⟨k.val, hma.trans (Finset.mem_Icc.mp k.property).1,
                (Finset.mem_Icc.mp k.property).2.trans hbN⟩ =
            pathPosition m N x t
              ⟨k.val, hma.trans (Finset.mem_Icc.mp k.property).1,
                (Finset.mem_Icc.mp k.property).2.trans hbN⟩
          then (1 : ℝ) else 0) /
            ((Finset.Icc a b).card : ℝ))) ∧
    conditionalOverlap p w m N hmN x hFinite a b hma hab hbN s =
      ∑' t : PathIncrements d (N - m),
        (polymerMeasure p w m N hmN x hFinite t).toReal *
          ((∑ k : ↥(Finset.Icc a b),
          if pathPosition m N x s
              ⟨k.val, hma.trans (Finset.mem_Icc.mp k.property).1,
                (Finset.mem_Icc.mp k.property).2.trans hbN⟩ =
            pathPosition m N x t
              ⟨k.val, hma.trans (Finset.mem_Icc.mp k.property).1,
                (Finset.mem_Icc.mp k.property).2.trans hbN⟩
          then (1 : ℝ) else 0) /
            ((Finset.Icc a b).card : ℝ))
)
```

## Related results

- [Theorem 1.2 · Endpoint distribution of a finite polymer](../results/DirectedPolymer.polymerMeasure_endpoint_probability.md) · Paths and partition functions
- [Theorem 1.30 · Squared derivatives of the log partition function and expected interval overlap](../results/DirectedPolymer.sum_sq_deriv_log_pointToPlane_eq_expectedIntervalOverlap.md) · Paths and partition functions
- [Theorem 6.10 · Conditional overlap bound for a fixed path](../results/DirectedPolymer.conditionalOverlap_sq_le_expectedIntervalOverlap.md) · Visits and overlap
- [Theorem 5.16 · Bounds on conditional and expected interval overlap](../results/DirectedPolymer.conditionalOverlap_and_expectedIntervalOverlap_bounds.md) · Free energy and critical points
- [Theorem 5.18 · Averaging the conditional overlap](../results/DirectedPolymer.tsum_polymerMeasure_mul_conditionalOverlap_eq_expectedIntervalOverlap.md) · Free energy and critical points

## Cite this result

[DP, Theorem 5.17] · `\cite[Theorem~5.17]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 5.17 in the bibliography](../bibliography.html?q=5.17)

- [Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · (1.21)–(1.22), p. 1091, and (2.1), p. 1092 and proof of Lemma 3.3, display after (3.22), p. 1098 (CSZ20)](../bibliography.html#CSZ20-sb)
- [Sourav Chatterjee · Definition 1.1 and (1.1), p. 704, proof of Proposition 1.4, pp. 707–708, and §2, p. 711 (Cha19)](../bibliography.html#Cha19-sf)
- [Path Overlap submission · Equations (1.10) and (2.2), pp. 3 and 7 (MS)](../bibliography.html#ms-ref-5-12)

Compare Chatterjee’s path overlap and the intersection calculation of Caravenna, Sun and Zygouras. Keep the terminal time fixed as the observation interval varies. The mean matching probability at one time is the sum of squared visit probabilities at that time.

Li, Sun, Wei and Zhang, submission copy, Equations (1.10) and (2.2), pp. 3 and 7. The fixed path is held constant while the second path is sampled. Taking the expectation of each meeting indicator gives the visit probability at the corresponding position.

**Overlap at fixed horizon** · Sourav Chatterjee · [Proof of the Path Localization Conjecture for Directed Polymers](https://doi.org/10.1007/s00220-019-03533-1) · [Communications in Mathematical Physics 370(2) (2019), 703–717](https://doi.org/10.1007/s00220-019-03533-1) · Published text · [arXiv 1806.04220v2](https://arxiv.org/pdf/1806.04220v2)

Published version · Definition 1.1 and (1.1), p. 704, proof of Proposition 1.4, pp. 707–708, and §2, p. 711 · arXiv 1806.04220v2 · Definition 1.1 and (1.1), p. 2, proof of Proposition 1.4, p. 6, and §2, p. 9 · The paper uses every arrival time and omits the starting point.

Holding the target path fixed and averaging over the other path gives the conditional overlap. The library includes arbitrary observation intervals and countable path sums.

**Visit probabilities and meetings** · Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [The two-dimensional KPZ equation in the entire subcritical regime](https://doi.org/10.1214/19-aop1383) · [The Annals of Probability 48(3) (2020), 1086–1127](https://doi.org/10.1214/19-aop1383) · Published text · [arXiv 1812.03911v3](https://arxiv.org/pdf/1812.03911v3)

Published version · (1.21)–(1.22), p. 1091, and (2.1), p. 1092 and proof of Lemma 3.3, display after (3.22), p. 1098 · arXiv 1812.03911v3 · (1.21)–(1.22), p. 6, and (2.1), p. 7 and proof of Lemma 3.3, display after (3.22), p. 14 · The calculation is unnumbered in both versions. Equation (3.22) itself bounds a probability.

First hold one path fixed. Averaging the meeting indicator over the other path gives the visit probability at the fixed path’s position. The paper takes both paths random.

**Source status** · The comparison uses the submission copy checked on 29 December 2026. Page numbers may change in the posted paper.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**S. Chatterjee**. Proof of the Path Localization Conjecture for Directed Polymers. Communications in Mathematical Physics 370 · Definition 1.1 and (1.1), p. 704 · Proposition 1.4, p. 705, proof pp. 707–708 · Lemmas 2.5–2.7, pp. 711–713. Passage checked. Chatterjee compares the overlap of two independent paths with the best fixed target for a law on finite nearest-neighbor paths. The library also handles countable path spaces and shorter observation intervals. The derivative in the proof of Lemma 2.6 concerns a visit probability. The library treats fixed bounded observables and the logarithm of the partition function separately.

- Sourav Chatterjee · [Proof of the Path Localization Conjecture for Directed Polymers](https://doi.org/10.1007/s00220-019-03533-1) · [Communications in Mathematical Physics 370(2) (2019), 703–717](https://doi.org/10.1007/s00220-019-03533-1) · [arXiv 1806.04220v2](https://arxiv.org/pdf/1806.04220v2) · [Passage](https://doi.org/10.1007/s00220-019-03533-1)

**F. Caravenna, R. Sun and N. Zygouras**. The two-dimensional KPZ equation in the entire subcritical regime. (1.21)–(1.22), p. 1091 · (2.1), p. 1092 · (3.5)–(3.6), p. 1096 · proof of Lemma 3.3, display after (3.22), p. 1098. Passage checked. Caravenna, Sun and Zygouras count meetings at the sites where disorder acts. To observe only part of a path under the full law, keep every weight and select the gradient components in the interval. The squared gradient sum gives the expected meeting count times the square of the inverse temperature. Divide the count by the number of times to obtain the expected fraction.

- Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [The two-dimensional KPZ equation in the entire subcritical regime](https://doi.org/10.1214/19-aop1383) · [The Annals of Probability 48(3) (2020), 1086–1127](https://doi.org/10.1214/19-aop1383) · [arXiv 1812.03911v3](https://arxiv.org/pdf/1812.03911v3) · [Passage](https://doi.org/10.1214/19-aop1383)

## Proof idea

Write the fraction of meetings as the average of the meeting indicators. At each time the expectation of the indicator is the probability of visiting the site occupied by the fixed path.

## Lean implementation

The library treats countable sums of visit probabilities. The companion used finite visit sums.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/free-energy.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.conditionalOverlap_eq_polymer_expectation_of_path_overlap.json)
