# Theorem 14.3 · Average endpoint overlap criterion for negative normalized free energy

[Numbered index](../numbers.html#n14.3) · [DP, Theorem 14.3]

Reader’s guide · Delocalization and removal of a layer · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.EndpointOverlapAndWeakDisorder.A5
#check DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap
```

[Dependency map](../maps/DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap.html) · [Text](../maps/DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap.md) · [Data](../maps/DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap.json)

## Mathematical statement

**Assumptions**

Fix the walk, starting site and admissible β. Require nonconstant normalized weights, a finite second moment of Y and a finite exponential moment of the disorder at −δβ for some 0 < δ ≤ 1.

Assume the normalized site weight Y differs from one with positive probability, E[Y²] < ∞ and E[exp(−δβω)] < ∞ for some 0 < δ ≤ 1. The disorder is then integrable. Almost surely, the normalized free energy is negative exactly when the average of I_n over n from 1 to N has positive lower limit as N grows. The same criterion holds for the average of R_(n,n).

## Comparison with the literature

**Different hypotheses or conclusions**

The predictive criterion has a counterpart in Comets, Shiga and Yoshida. Here the characterization also uses averages of the weighted endpoint overlaps.

[Comets, Shiga and Yoshida (2003) · Corollary 2.2](https://doi.org/10.3150/bj/1066223275)

With the duration as normalizing sequence the cited comparison concerns predictive overlap. Identifying the limit with normalized free energy and comparing successive endpoint laws gives the criterion for weighted endpoint overlaps as well. The positive lower limit concerns averages in time.

**Outstanding reference question**

- Check the passage in the published edition before quoting its numbering there.

[Compare by topic](../comparisons.html#n14.3)

## Setting and notation

- For two independent paths under the polymer law in the same environment, R_(N,k) is the probability of a meeting at time k with terminal time N. It is the sum of squared visit probabilities. R_N is its average over times 1 through N.
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.
- Y denotes a normalized site weight and ω the disorder at that site. For n ≥ 1, I_n is the sum of squared probabilities for the predicted location at n before applying the weight at n. R_(n,n) uses the endpoint law after that weight is applied.

## Scope

- For each n the prediction and the weighted endpoint both refer to the step arriving at n. The formal sums start at index zero, which represents the first step.
- At β = 0 every normalized weight is one. The result excludes this case, even for nonconstant disorder.
- The terminal time changes with the summation index. This criterion concerns endpoint overlap. Full-path overlap instead uses one terminal time for all the visits in the average.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.EndpointOverlapAndWeakDisorder.A5

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.EndpointOverlapAndWeakDisorder.A5
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν),
  let Y : ℝ → ℝ := fun r => (normalizedDisorderWeight ν β hExp r).val
  (¬ (∀ᵐ r ∂ν, Y r = 1)) →
  Integrable (fun r => Y r ^ 2) ν →
  (∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    Integrable (fun r : ℝ => Real.exp ((-δ * β) * r)) ν) →
  ∃ hAbs : Integrable (fun r : ℝ => |r|) ν,
  ∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω] (p : PMF (LatticeSite d))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  let I : ℕ → Ω → ℝ := fun n η =>
    let w := gibbsFactor β (fun j => ω j η)
    if h : pointToPlanePartitionFunction p w 0 n (Nat.zero_le n) x ≠ ∞ then
      predictiveEndpointOverlap p w 0 (n + 1) (Nat.zero_lt_succ n) x h
    else 0
  let R : ℕ → Ω → ℝ := fun n η =>
    let w := gibbsFactor β (fun j => ω j η)
    if h : pointToPlanePartitionFunction p w 0 (n + 1) (Nat.zero_le _) x ≠ ∞ then
      expectedIntervalOverlap p w 0 (n + 1) (Nat.zero_le _) x h
        (n + 1) (n + 1) (Nat.zero_le _) le_rfl le_rfl
    else 0
  let F := normalizedFreeEnergy p ν β hExp hAbs
  ∀ᵐ η ∂P,
    (F < 0 ↔ 0 < Filter.liminf
      (fun N : ℕ => (∑ n ∈ Finset.range N, I n η) / (N : ℝ)) atTop) ∧
    (F < 0 ↔ 0 < Filter.liminf
      (fun N : ℕ => (∑ n ∈ Finset.range N, R n η) / (N : ℝ)) atTop)
)
```

## Related results

- [Theorem 14.1 · Delocalization in weak disorder via the expected supremum of visit probabilities](../results/DirectedPolymer.tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder.md) · Delocalization and removal of a layer
- [Theorem 14.6 · Vanishing expected full-path overlap in weak disorder](../results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_weakDisorder.md) · Delocalization and removal of a layer
- [Theorem 14.2 · Vanishing mean maximal overlap on macroscopic intervals in weak disorder](../results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_weakDisorder.md) · Delocalization and removal of a layer
- [Theorem 14.7 · Vanishing mean overlap below the critical inverse temperature](../results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_lt_criticalInverseTemperature.md) · Delocalization and removal of a layer
- [Theorem 14.8 · Vanishing mean maximal overlap on macroscopic intervals for 0 < β < β_c](../results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_lt_criticalInverseTemperature.md) · Delocalization and removal of a layer
- [Theorem 14.4 · Weighted bound on the largest visit probability](../results/DirectedPolymer.integral_normalizedPointToPlane_mul_sup_polymerVisitProbability_le.md) · Delocalization and removal of a layer

## Cite this result

[DP, Theorem 14.3] · `\cite[Theorem~14.3]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

### Citing the comparison

For the characterization by the time averages of endpoint overlaps we use [DP, Theorem 14.3]. Compare the predictive criterion in Comets, Shiga and Yoshida (2003, Corollary 2.2).

~~~tex
For the characterization by the time averages of endpoint overlaps we use~\cite[Theorem~14.3]{DirectedPolymer010}. Compare the predictive criterion in Comets, Shiga and Yoshida~\cite[Corollary 2.2]{CometsShigaYoshida2003}.
~~~

[Paper and library BibTeX](../citations/theorem-14.3.bib)

## Mathematical sources

[Find Theorem 14.3 in the bibliography](../bibliography.html?q=14.3)

- [Philippe Carmona, Yueyun Hu · p. 433 and Proposition 5.1, (5.1)–(5.3), p. 444 (CH02)](../bibliography.html#CH02-sd)
- [Francis Comets · Corollary 6.3 (Com07)](../bibliography.html#Com07-r3)
- [Francis Comets, Tokuzo Shiga, Nobuo Yoshida · Corollary 2.2 (CSY03)](../bibliography.html#CSY03-r3)

Comets, Shiga and Yoshida, Corollary 2.2 in the journal edition, give a related predictive criterion when the normalizing sequence equals the duration. Comets compares free energy with the largest predictive mass. Here the positive lower limit of the averages is characterized for both predictive and weighted endpoint overlaps.

**Predictive overlap** · Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · Published text · [author manuscript dated 24 July 2002](https://www.math.nagoya-u.ac.jp/~noby/pdf/csy.pdf)

Published version · Corollary 2.2, (2.4)–(2.5), pp. 708–709 · author manuscript dated 24 July 2002 · Corollary 1.2, (1.14)–(1.15), p. 5 · The results and estimates have moved to Sections 2 and 3 of the journal article. The overlap still uses the weights through the preceding time.

Take the deterministic normalizing sequence equal to the duration. Identification with free energy and passage from the predictive law to the weighted endpoint law are additional steps.

**Comparison** · Philippe Carmona, Yueyun Hu · [On the partition function of a directed polymer in a Gaussian random environment](https://doi.org/10.1007/s004400200213) · [Probability Theory and Related Fields 124(3) (2002), 431–457](https://doi.org/10.1007/s004400200213) · [Article text](https://link.springer.com/content/pdf/10.1007/s004400200213.pdf)

p. 433 and Proposition 5.1, (5.1)–(5.3), p. 444

The disorder in this comparison is Gaussian.

**Localization and average overlap** · Francis Comets · [Weak disorder for low dimensional polymers: The model of stable laws](https://www.math-mprf.org/journal/articles/id1139/) · [Markov Processes and Related Fields 13(4) (2007), 681–696](https://www.math-mprf.org/journal/articles/id1139/) · [Passage checked in arXiv math/0603390v1](https://arxiv.org/pdf/math/0603390v1)

pp. 8 and 16–17 · Proposition 3.1, Theorem 6.2 (6.27), Definition 6.1 and Corollary 6.3 · Use the numbering of arXiv math/0603390v1 only. The published passage remains to be checked.

Comets assumes a walk in the domain of attraction of a full-dimensional stable law and nonconstant disorder with all exponential moments. Corollary 6.3 uses the largest predictive mass. Its square bounds the predictive overlap from below and the mass itself bounds it from above. Averaging and applying Jensen gives the same positivity criterion for the lower limit. Passing to weighted endpoints needs the separate one-step comparison.

**Source status** · The preprint locations have been checked in the indicated versions. Published numbering is unconfirmed for those passages.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Carmona and Hu · Comets, Shiga and Yoshida · Comets**. Endpoint overlap and disorder. Carmona and Hu (2002), p. 433 and Proposition 5.1, (5.1)–(5.3), p. 444 · Comets, Shiga and Yoshida, Theorem 2.1 and Corollary 2.2, pp. 708–709 · math/0603390v1, Theorem 6.2 and Corollary 6.3, pp. 16–17. Comparison of endpoint conventions. For simple symmetric walk and standard Gaussian disorder at positive inverse temperature, Carmona and Hu characterize weak disorder by almost sure summability of the weighted endpoint overlaps. Each term uses its own terminal time. Comets, Shiga and Yoshida use the predictive endpoint before applying the current weights. Comets defines localization by a positive lower limit of averages of the largest predictive mass. The predictive overlap lies between the square of that mass and the mass itself. Weighted endpoints and uniform estimates over later horizons require separate arguments.

- Philippe Carmona, Yueyun Hu · [On the partition function of a directed polymer in a Gaussian random environment](https://doi.org/10.1007/s004400200213) · [Probability Theory and Related Fields 124(3) (2002), 431–457](https://doi.org/10.1007/s004400200213) · [Article text](https://link.springer.com/content/pdf/10.1007/s004400200213.pdf) · [Passage](https://link.springer.com/article/10.1007/s004400200213)

- Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · [author manuscript dated 24 July 2002](https://www.math.nagoya-u.ac.jp/~noby/pdf/csy.pdf) · [Passage](https://doi.org/10.3150/bj/1066223275)

- Francis Comets · [Weak disorder for low dimensional polymers: The model of stable laws](https://www.math-mprf.org/journal/articles/id1139/) · [Markov Processes and Related Fields 13(4) (2007), 681–696](https://www.math-mprf.org/journal/articles/id1139/) · [arXiv math/0603390v1](https://arxiv.org/pdf/math/0603390v1) · [Passage](https://arxiv.org/pdf/math/0603390v1#page=16)

## Proof idea

When the partition function tends to zero, its negative logarithm is eventually bounded above and below by positive multiples of the cumulative predictive overlap. Divide by the duration and use the almost sure free energy limit. When the partition function has a positive limit, the predictive overlaps are summable and the normalized free energy vanishes. The predictive overlap is bounded above and below by positive multiples of the preceding endpoint overlap, so the two averages have positive lower limits in exactly the same cases.

## Lean implementation

The library uses earlier endpoint, predictive overlap and layer removal calculations.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/delocalization.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap.json)
