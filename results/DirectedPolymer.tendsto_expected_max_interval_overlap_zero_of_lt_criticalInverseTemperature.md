# Theorem 14.8 · Vanishing mean maximal overlap on macroscopic intervals for 0 < β < β_c

[Numbered index](../numbers.html#n14.8) · [DP, Theorem 14.8]

Reader’s guide · Delocalization and removal of a layer · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.CriticalInverseTemperature.C2
#check DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_lt_criticalInverseTemperature
```

[Dependency map](../maps/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_lt_criticalInverseTemperature.html) · [Text](../maps/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_lt_criticalInverseTemperature.md) · [Data](../maps/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_lt_criticalInverseTemperature.json)

## Mathematical statement

**Assumptions**

Use a nonconstant disorder law and a positive β strictly below β_c. The walk law and start are fixed. Admissibility follows from being below the critical inverse temperature.

Fix nonconstant disorder, a starting site, 0 < β < β_c and 0 < η ≤ 1. In each environment maximize the conditional expected fraction of meetings over intervals in 1 through N containing at least ηN times. The maximum is integrable and its expectation tends to zero as N grows. The partition functions are almost surely finite for every N.

## Comparison with the literature

**Deduction · Manuscript comparison**

Average the visit probability estimate over time. For macroscopic intervals the reciprocal of the minimum relative length bounds the loss. Below criticality use the phase criterion.

**Outstanding reference question**

- Check the numbering and pages against the posted arXiv version when it appears.

[Compare by topic](../comparisons.html#n14.8)

## Setting and notation

- β₂ is the threshold for bounded second moments. β_c is the threshold for weak disorder. Their definitions concern nonnegative inverse temperatures.
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.
- For two independent paths under the polymer law in the same environment, R_(N,k) is the probability of a meeting at time k with terminal time N. It is the sum of squared visit probabilities. R_N is its average over times 1 through N.
- The inverse temperature is restricted to the nonnegative branch in the definition of the critical parameters.

## Scope

- The minimum fraction of the total duration is positive and fixed. Maximize over the intervals before taking the disorder expectation.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.CriticalInverseTemperature.C2

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.CriticalInverseTemperature.C2
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem tendsto_expected_max_interval_overlap_zero_of_lt_criticalInverseTemperature : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hν : ¬ ∃ c : ℝ, ∀ᵐ r ∂ν, r = c)
  (β : ℝ) (hβ : 0 < β) (hlt : ENNReal.ofReal β < criticalInverseTemperature p ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1),
  let M : ℕ+ → Ω → ℝ := fun N ζ =>
    let w := gibbsFactor β (fun j => ω j ζ)
    if h : pointToPlanePartitionFunction p w 0 N (Nat.zero_le _) x ≠ ∞ then
      ⨆ I : {ab : ℕ × ℕ // 1 ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ N ∧
            η * (N : ℝ) ≤ ((Finset.Icc ab.1 ab.2).card : ℝ)},
        expectedIntervalOverlap p w 0 N (Nat.zero_le _) x h
          I.val.1 I.val.2 (Nat.zero_le _) I.property.2.1 I.property.2.2.1
    else 0
  (∀ᵐ ζ ∂P, ∀ N : ℕ+,
    pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j ζ))
      0 N (Nat.zero_le _) x ≠ ∞) ∧
  (∀ N : ℕ+, Integrable (M N) P) ∧
  Tendsto (fun N : ℕ+ => ∫ ζ, M N ζ ∂P) atTop (𝓝 0)
)
```

## Related results

- [Theorem 14.3 · Average endpoint overlap criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap.md) · Delocalization and removal of a layer
- [Theorem 14.1 · Delocalization in weak disorder via the expected supremum of visit probabilities](../results/DirectedPolymer.tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder.md) · Delocalization and removal of a layer
- [Theorem 14.6 · Vanishing expected full-path overlap in weak disorder](../results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_weakDisorder.md) · Delocalization and removal of a layer
- [Theorem 14.2 · Vanishing mean maximal overlap on macroscopic intervals in weak disorder](../results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_weakDisorder.md) · Delocalization and removal of a layer
- [Theorem 14.7 · Vanishing mean overlap below the critical inverse temperature](../results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_lt_criticalInverseTemperature.md) · Delocalization and removal of a layer
- [Theorem 3.3 · Weak disorder below the critical point](../results/DirectedPolymer.weakDisorder_of_lt_criticalInverseTemperature.md) · Martingales and disorder phases

## Cite this result

[DP, Theorem 14.8] · `\cite[Theorem~14.8]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 14.8 in the bibliography](../bibliography.html?q=14.8)

- [Philippe Carmona, Yueyun Hu · p. 433 and Proposition 5.1, (5.1)–(5.3), p. 444 (CH02)](../bibliography.html#CH02-sd)
- [Francis Comets, Tokuzo Shiga, Nobuo Yoshida · (2.1), Theorem 2.1 and Corollary 2.2, pp. 708–709 (CSY03)](../bibliography.html#CSY03-sk)
- [Francis Comets, Nobuo Yoshida · § 4 (CY06)](../bibliography.html#r-overlap)
- [Path Overlap submission · Equations (1.11) and (1.13), pp. 3 and 5 (MS)](../bibliography.html#ms-ref-13-22)

The overlap at one time is at most the largest visit probability. Average this estimate over times. For intervals of a fixed positive fraction of the horizon, divide the whole-path bound by that fraction. The below-critical applications use the phase criterion.

Li, Sun, Wei and Zhang, submission copy, Equations (1.11) and (1.13), pp. 3 and 5. If every eligible interval occupies at least a fixed positive fraction of the horizon, its overlap is at most the full overlap divided by that fraction. Take the maximum before averaging over disorder.

**Earlier overlap criterion** · Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · Published text · [author manuscript dated 24 July 2002](https://www.math.nagoya-u.ac.jp/~noby/pdf/csy.pdf)

Published version · (2.1), Theorem 2.1 and Corollary 2.2, pp. 708–709 · author manuscript dated 24 July 2002 · Theorem 1.1 and Corollary 1.2, pp. 4–5 · The results and estimates have moved to Sections 2 and 3 of the journal article. The overlap still uses the weights through the preceding time.

These concern the sum of predictive overlaps. A visit at a given time can also depend on future weights. Uniformity over longer terminal times, full paths and long subintervals requires further estimates.

**Comparison** · Philippe Carmona, Yueyun Hu · [On the partition function of a directed polymer in a Gaussian random environment](https://doi.org/10.1007/s004400200213) · [Probability Theory and Related Fields 124(3) (2002), 431–457](https://doi.org/10.1007/s004400200213) · [Article text](https://link.springer.com/content/pdf/10.1007/s004400200213.pdf)

p. 433 and Proposition 5.1, (5.1)–(5.3), p. 444

The disorder in this comparison is Gaussian.

**Comparison** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

§4, (4.1)–(4.3) and Proposition 4.1, p. 1756, Proposition 4.3 and (4.7), p. 1758

Proposition 4.3 already takes the supremum over initial segment lengths after averaging over disorder. The proof first controls the weighted variation.

**Source status** · The comparison uses the submission copy checked on 29 December 2026. Page numbers may change in the posted paper.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Comets and Yoshida**. Weak disorder and the critical parameter. Comets and Yoshida, Theorem 3.2(a), (3.11) and Lemma 3.3, pp. 1753–1754. Comparison from the recorded source review. The statements about long intervals use the separate delocalization estimate. They are consequences in the phase specified here.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

**Carmona and Hu · Comets, Shiga and Yoshida · Comets**. Endpoint overlap and disorder. Carmona and Hu (2002), p. 433 and Proposition 5.1, (5.1)–(5.3), p. 444 · Comets, Shiga and Yoshida, Theorem 2.1 and Corollary 2.2, pp. 708–709 · math/0603390v1, Theorem 6.2 and Corollary 6.3, pp. 16–17. Comparison of endpoint conventions. For simple symmetric walk and standard Gaussian disorder at positive inverse temperature, Carmona and Hu characterize weak disorder by almost sure summability of the weighted endpoint overlaps. Each term uses its own terminal time. Comets, Shiga and Yoshida use the predictive endpoint before applying the current weights. Comets defines localization by a positive lower limit of averages of the largest predictive mass. The predictive overlap lies between the square of that mass and the mass itself. Weighted endpoints and uniform estimates over later horizons require separate arguments.

- Philippe Carmona, Yueyun Hu · [On the partition function of a directed polymer in a Gaussian random environment](https://doi.org/10.1007/s004400200213) · [Probability Theory and Related Fields 124(3) (2002), 431–457](https://doi.org/10.1007/s004400200213) · [Article text](https://link.springer.com/content/pdf/10.1007/s004400200213.pdf) · [Passage](https://link.springer.com/article/10.1007/s004400200213)

- Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · [author manuscript dated 24 July 2002](https://www.math.nagoya-u.ac.jp/~noby/pdf/csy.pdf) · [Passage](https://doi.org/10.3150/bj/1066223275)

- Francis Comets · [Weak disorder for low dimensional polymers: The model of stable laws](https://www.math-mprf.org/journal/articles/id1139/) · [Markov Processes and Related Fields 13(4) (2007), 681–696](https://www.math-mprf.org/journal/articles/id1139/) · [arXiv math/0603390v1](https://arxiv.org/pdf/math/0603390v1) · [Passage](https://arxiv.org/pdf/math/0603390v1#page=16)

## Proof idea

The strict inequalities on the inverse temperature give weak disorder and nonconstant normalized weights. Apply the interval estimate in weak disorder with the prescribed minimum fraction of the duration held fixed.

## Lean implementation

The library uses its phase comparison and visit estimates, with earlier arguments from the Path Overlap formalization.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/delocalization.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_lt_criticalInverseTemperature.json)
