# Theorem 5.16 · Bounds on conditional and expected interval overlap

[Numbered index](../numbers.html#n5.16) · [DP, Theorem 5.16]

Reader’s guide · Free energy and critical points · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.FiniteVolume.Overlaps
#check DirectedPolymer.conditionalOverlap_and_expectedIntervalOverlap_bounds
```

[Dependency map](../maps/DirectedPolymer.conditionalOverlap_and_expectedIntervalOverlap_bounds.html) · [Text](../maps/DirectedPolymer.conditionalOverlap_and_expectedIntervalOverlap_bounds.md) · [Data](../maps/DirectedPolymer.conditionalOverlap_and_expectedIntervalOverlap_bounds.json)

## Mathematical statement

**Assumptions**

Keep a fixed field of positive weights and a finite free partition function from m to N. Observe the inclusive interval from a through b with m ≤ a ≤ b ≤ N.

For every interval of times from a through b with m ≤ a ≤ b ≤ N, the conditional overlap of any fixed path and the expected interval overlap both lie between zero and one.

## Comparison with the literature

**Deduction**

Decomposition through the visited site gives the marginal probability. Averaging squared marginal probabilities compares two independent paths under the same polymer law.

[Compare by topic](../comparisons.html#n5.16)

## Setting and notation

- For times m ≤ n, a path starting at x at time m collects the weights of its arrivals at times m + 1 through n. A free endpoint means summing over all terminal sites.
- For a fixed terminal time N, the visit probability at a time j ≤ N uses the polymer law up to N. An interval from a to b includes both endpoints.

## Scope

- The law still has terminal time N even if b is earlier. The mean is over paths in the same environment.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.GibbsOverlap.OverlapBounds

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.FiniteVolume.Overlaps
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem conditionalOverlap_and_expectedIntervalOverlap_bounds : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N hmN x ≠ ∞),
  ∀ (a b : ℕ) (hma : m ≤ a) (hab : a ≤ b) (hbN : b ≤ N),
    (∀ s : PathIncrements d (N - m),
      0 ≤ conditionalOverlap p w m N hmN x hFinite a b hma hab hbN s ∧
      conditionalOverlap p w m N hmN x hFinite a b hma hab hbN s ≤ 1) ∧
    0 ≤ expectedIntervalOverlap p w m N hmN x hFinite a b hma hab hbN ∧
    expectedIntervalOverlap p w m N hmN x hFinite a b hma hab hbN ≤ 1
)
```

## Related results

- [Theorem 1.2 · Endpoint distribution of a finite polymer](../results/DirectedPolymer.polymerMeasure_endpoint_probability.md) · Paths and partition functions
- [Theorem 1.30 · Squared derivatives of the log partition function and expected interval overlap](../results/DirectedPolymer.sum_sq_deriv_log_pointToPlane_eq_expectedIntervalOverlap.md) · Paths and partition functions
- [Theorem 6.10 · Conditional overlap bound for a fixed path](../results/DirectedPolymer.conditionalOverlap_sq_le_expectedIntervalOverlap.md) · Visits and overlap
- [Theorem 5.15 · Visit probability from two partition functions](../results/DirectedPolymer.polymerVisitProbability_eq_partition_function_ratio.md) · Free energy and critical points
- [Theorem 5.17 · Conditional overlap as an expected fraction of meetings](../results/DirectedPolymer.conditionalOverlap_eq_polymer_expectation_of_path_overlap.md) · Free energy and critical points

## Cite this result

[DP, Theorem 5.16] · `\cite[Theorem~5.16]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 5.16 in the bibliography](../bibliography.html?q=5.16)

- [Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · (1.21)–(1.22), p. 1091, and (2.1), p. 1092 and proof of Lemma 3.3, display after (3.22), p. 1098 (CSZ20)](../bibliography.html#CSZ20-sb)
- [Sourav Chatterjee · Definition 1.1 and (1.1), p. 704, proof of Proposition 1.4, pp. 707–708, and §2, p. 711 (Cha19)](../bibliography.html#Cha19-sf)

Compare Chatterjee’s path overlap and the intersection calculation of Caravenna, Sun and Zygouras. Keep the terminal time fixed as the observation interval varies. The mean matching probability at one time is the sum of squared visit probabilities at that time.

**Overlap at fixed horizon** · Sourav Chatterjee · [Proof of the Path Localization Conjecture for Directed Polymers](https://doi.org/10.1007/s00220-019-03533-1) · [Communications in Mathematical Physics 370(2) (2019), 703–717](https://doi.org/10.1007/s00220-019-03533-1) · Published text · [arXiv 1806.04220v2](https://arxiv.org/pdf/1806.04220v2)

Published version · Definition 1.1 and (1.1), p. 704, proof of Proposition 1.4, pp. 707–708, and §2, p. 711 · arXiv 1806.04220v2 · Definition 1.1 and (1.1), p. 2, proof of Proposition 1.4, p. 6, and §2, p. 9 · The paper uses every arrival time and omits the starting point.

The bounds follow because each term is a probability of a match. The library makes this explicit for both interval averages.

**Visit probabilities and meetings** · Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [The two-dimensional KPZ equation in the entire subcritical regime](https://doi.org/10.1214/19-aop1383) · [The Annals of Probability 48(3) (2020), 1086–1127](https://doi.org/10.1214/19-aop1383) · Published text · [arXiv 1812.03911v3](https://arxiv.org/pdf/1812.03911v3)

Published version · (1.21)–(1.22), p. 1091, and (2.1), p. 1092 and proof of Lemma 3.3, display after (3.22), p. 1098 · arXiv 1812.03911v3 · (1.21)–(1.22), p. 6, and (2.1), p. 7 and proof of Lemma 3.3, display after (3.22), p. 14 · The calculation is unnumbered in both versions. Equation (3.22) itself bounds a probability.

The bounds follow from averaging probabilities over a nonempty interval, first for a fixed path and then under the polymer law. The paper instead needs a bound on the gradient for a concentration argument.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**S. Chatterjee**. Proof of the Path Localization Conjecture for Directed Polymers. Communications in Mathematical Physics 370 · Definition 1.1 and (1.1), p. 704 · Proposition 1.4, p. 705, proof pp. 707–708 · Lemmas 2.5–2.7, pp. 711–713. Passage checked. Chatterjee compares the overlap of two independent paths with the best fixed target for a law on finite nearest-neighbor paths. The library also handles countable path spaces and shorter observation intervals. The derivative in the proof of Lemma 2.6 concerns a visit probability. The library treats fixed bounded observables and the logarithm of the partition function separately.

- Sourav Chatterjee · [Proof of the Path Localization Conjecture for Directed Polymers](https://doi.org/10.1007/s00220-019-03533-1) · [Communications in Mathematical Physics 370(2) (2019), 703–717](https://doi.org/10.1007/s00220-019-03533-1) · [arXiv 1806.04220v2](https://arxiv.org/pdf/1806.04220v2) · [Passage](https://doi.org/10.1007/s00220-019-03533-1)

**F. Caravenna, R. Sun and N. Zygouras**. The two-dimensional KPZ equation in the entire subcritical regime. (1.21)–(1.22), p. 1091 · (2.1), p. 1092 · (3.5)–(3.6), p. 1096 · proof of Lemma 3.3, display after (3.22), p. 1098. Passage checked. Caravenna, Sun and Zygouras count meetings at the sites where disorder acts. To observe only part of a path under the full law, keep every weight and select the gradient components in the interval. The squared gradient sum gives the expected meeting count times the square of the inverse temperature. Divide the count by the number of times to obtain the expected fraction.

- Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [The two-dimensional KPZ equation in the entire subcritical regime](https://doi.org/10.1214/19-aop1383) · [The Annals of Probability 48(3) (2020), 1086–1127](https://doi.org/10.1214/19-aop1383) · [arXiv 1812.03911v3](https://arxiv.org/pdf/1812.03911v3) · [Passage](https://doi.org/10.1214/19-aop1383)

## Proof idea

Each term averaged along a fixed path is a probability. For the expected overlap, the sum of squared visit probabilities at each time is at most their sum, which is one. Both time averages inherit the bounds.

## Lean implementation

The library treats countable sums of visit probabilities. The companion used finite visit sums.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/free-energy.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.conditionalOverlap_and_expectedIntervalOverlap_bounds.json)
