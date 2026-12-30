# Theorem 14.1 · Delocalization in weak disorder via the expected supremum of visit probabilities

[Numbered index](../numbers.html#n14.1) · [DP, Theorem 14.1]

Reader’s guide · Delocalization and removal of a layer · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.EndpointOverlapAndWeakDisorder.B2
#check DirectedPolymer.tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder
```

[Dependency map](../maps/DirectedPolymer.tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder.html) · [Text](../maps/DirectedPolymer.tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder.md) · [Data](../maps/DirectedPolymer.tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder.json)

## Mathematical statement

Fix the starting site of a lattice walk with independent, identically distributed increments. The disorder variables at the space-time sites are independent and have the same law. Write ω(1,0) for the disorder at time one at the origin. Fix the inverse temperature β such that the weight exp(βω(1,0)) is nonconstant and has finite mean. Assume weak disorder.

Write μ_N^ω for the polymer law of length N in environment ω and S_k for the position at time k. As k tends to infinity,

$$
\mathbb{E}[\sup_{N\ge k}\sup_{x}\mu_{N}^{\omega}(S_{k}=x)]\to 0
$$

For each environment, first take the supremum of the visit probability at time k over all sites x and all terminal times N ≥ k. Then average over the disorder.

## Comparison with the literature

### What changes when the polymer continues beyond the observation time?

If N = k, the position at time k is the endpoint. If N > k, the disorder after time k can also affect the probability of visiting a given site at time k.

**[Carmona and Hu (2002)](https://doi.org/10.1007/s004400200213)** · p. 433 and Proposition 5.1, (5.1)–(5.3), p. 444

For simple symmetric walk in standard Gaussian disorder at β > 0, weak disorder implies that the sum of the endpoint overlaps is finite almost surely. Consequently, the largest endpoint probability tends to zero almost surely and in mean.

**In the library**

In weak disorder, the expected supremum of the visit probabilities at time k tends to zero even when the supremum includes every length N ≥ k. This holds for any lattice increment law and nonconstant site weights of finite mean.

The polymer length can therefore be chosen after observing the environment. Restricting the supremum to N = k gives convergence in mean for the largest endpoint probability.

For a polymer of length k, the endpoint overlap is the sum of the squared endpoint probabilities. This sum bounds the square of the largest endpoint probability. Since the overlaps are summable, they tend to zero almost surely. The largest endpoint probability therefore tends to zero almost surely and, by bounded convergence, in mean.

### Compare statements and assumptions

- [Theorem 14.4 · Weighted bound on the largest visit probability](../results/DirectedPolymer.integral_normalizedPointToPlane_mul_sup_polymerVisitProbability_le.md)



The comparison concerns the mean of the largest endpoint probability, a consequence of Carmona and Hu’s summability result. Here the supremum includes all later horizons before averaging. This does not imply their almost sure summability conclusion.

[All comparisons](../comparisons.html#n14.1)

## Setting and notation

- Weak disorder means that the normalized partition function converges almost surely to a finite, strictly positive limit as the duration tends to infinity.
- The overlap at time k is the probability that two independent paths sampled from μ_N^ω meet at that time.

## Scope

- As k increases, the walk law, disorder law, inverse temperature and starting site stay fixed. For each k, the supremum includes all lengths N ≥ k.
- Almost surely, the partition functions are finite for every positive length. The supremum in the display is integrable for each k ≥ 1.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.EndpointOverlapAndWeakDisorder.B2

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.EndpointOverlapAndWeakDisorder.B2
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν),
  let Y : ℝ → ℝ := fun r => (normalizedDisorderWeight ν β hExp r).val
  (¬ (∀ᵐ r ∂ν, Y r = 1)) →
  ∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω] (p : PMF (LatticeSite d))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  WeakDisorder p ν β hExp P ω x →
  let M : ℕ+ → Ω → ℝ := fun k η =>
    let w := gibbsFactor β (fun j => ω j η)
    ⨆ N : {N : ℕ // (k : ℕ) ≤ N},
      if h : pointToPlanePartitionFunction p w 0 N.val (Nat.zero_le _) x ≠ ∞ then
        ⨆ y : LatticeSite d, polymerVisitProbability p w 0 N.val (Nat.zero_le _) x h
          ⟨(k : ℕ), Nat.zero_le _, N.property⟩ y
      else 0
  (∀ᵐ η ∂P, ∀ N : ℕ+,
    pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η))
      0 N (Nat.zero_le _) x ≠ ∞) ∧
  (∀ k : ℕ+, Integrable (M k) P) ∧
  Tendsto (fun k : ℕ+ => ∫ η, M k η ∂P) atTop (𝓝 0)
)
```

## Related results

- [Theorem 16.3 · Convergence in mean in total variation, uniformly over initial segment lengths](../results/DirectedPolymer.polymerPrefixProbability_totalVariation_uniform.md) · Infinite-volume polymer measures
- [Theorem 16.13 · Almost sure convergence of visit probabilities at a fixed time](../results/DirectedPolymer.ae_tendsto_polymerVisitProbability_totalVariation.md) · Infinite-volume polymer measures
- [Theorem 14.3 · Average endpoint overlap criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap.md) · Delocalization and removal of a layer
- [Theorem 14.6 · Vanishing expected full-path overlap in weak disorder](../results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_weakDisorder.md) · Delocalization and removal of a layer
- [Theorem 14.2 · Vanishing mean maximal overlap on macroscopic intervals in weak disorder](../results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_weakDisorder.md) · Delocalization and removal of a layer
- [Theorem 14.4 · Weighted bound on the largest visit probability](../results/DirectedPolymer.integral_normalizedPointToPlane_mul_sup_polymerVisitProbability_le.md) · Delocalization and removal of a layer
- [Theorem 14.5 · Vanishing expected supremum of single-time overlap over terminal times in weak disorder with nonconstant normalized weights](../results/DirectedPolymer.tendsto_expected_sup_single_time_overlap_zero_of_weakDisorder.md) · Delocalization and removal of a layer
- [Definition 5.11 · Polymer visit probability](../results/DirectedPolymer.polymerVisitProbability.md) · Free energy and critical points

## Cite this result

Library version 0.1.0 · DOI 10.5281/zenodo.25719403.

[DP, Theorem 14.1].

### With the published comparison

For simple symmetric walk in standard Gaussian disorder at β > 0, Carmona and Hu (2002, Proposition 5.1) prove that the endpoint overlaps are almost surely summable in weak disorder. For visits at time k, we use a result that also covers longer polymers. In each environment, take the supremum of the visit probability at time k over all sites and all lengths N ≥ k. In weak disorder with nonconstant site weights of finite mean, the expectation of this supremum tends to zero as k tends to infinity. See [DP, Theorem 14.1].

~~~tex
For simple symmetric walk in standard Gaussian disorder at \(\beta > 0\), Carmona and Hu~\cite[Proposition~5.1]{CarmonaHu2002} prove that the endpoint overlaps are almost surely summable in weak disorder. For visits at time \(k\), we use a result that also covers longer polymers. In each environment, take the supremum of the visit probability at time \(k\) over all sites and all lengths \(N \ge k\). In weak disorder with nonconstant site weights of finite mean, the expectation of this supremum tends to zero as \(k\) tends to infinity. See \cite[Theorem~14.1]{DirectedPolymer010}.
~~~

[Download the bibliography](../citations/visits.bib) · [Machine-readable citation and LaTeX](./DirectedPolymer.tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder.json)

## Mathematical sources

[Find Theorem 14.1 in the bibliography](../bibliography.html?q=14.1)

- [Philippe Carmona, Yueyun Hu · p. 433 and Proposition 5.1, (5.1)–(5.3), p. 444 (CH02)](../bibliography.html#CH02-sd)
- [Francis Comets, Tokuzo Shiga, Nobuo Yoshida · (2.1), Theorem 2.1 and Corollary 2.2, pp. 708–709 (CSY03)](../bibliography.html#CSY03-sk)
- [Francis Comets, Nobuo Yoshida · § 4 (CY06)](../bibliography.html#r-overlap)

Carmona and Hu’s endpoint result implies convergence in mean for the largest endpoint probability. Here the supremum also includes every later horizon. The proof uses a weighted visit bound, a submartingale maximal inequality and control of small denominators. The infinite-volume polymer provides a related comparison.

**Earlier overlap criterion** · Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · Published text · [author manuscript dated 24 July 2002](https://www.math.nagoya-u.ac.jp/~noby/pdf/csy.pdf)

Published version · (2.1), Theorem 2.1 and Corollary 2.2, pp. 708–709 · author manuscript dated 24 July 2002 · Theorem 1.1 and Corollary 1.2, pp. 4–5 · The results and estimates have moved to Sections 2 and 3 of the journal article. The overlap still uses the weights through the preceding time.

These concern the sum of predictive overlaps. A visit at a given time can also depend on future weights. Uniformity over longer terminal times, full paths and long subintervals requires further estimates.

**Comparison** · Philippe Carmona, Yueyun Hu · [On the partition function of a directed polymer in a Gaussian random environment](https://doi.org/10.1007/s004400200213) · [Probability Theory and Related Fields 124(3) (2002), 431–457](https://doi.org/10.1007/s004400200213) · [Article text](https://link.springer.com/content/pdf/10.1007/s004400200213.pdf)

p. 433 and Proposition 5.1, (5.1)–(5.3), p. 444

For simple symmetric walk in standard Gaussian disorder at positive inverse temperature, Carmona and Hu obtain almost sure summability of the endpoint overlaps in weak disorder. The largest endpoint probability is bounded by the square root of the endpoint overlap. It therefore tends to zero almost surely and, by bounded convergence, in mean. The library extends this last conclusion in mean to a supremum over later horizons.

**Comparison** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

§4, (4.1)–(4.3) and Proposition 4.1, p. 1756, Proposition 4.3 and (4.7), p. 1758

Proposition 4.3 already takes the supremum over initial segment lengths after averaging over disorder. The proof first controls the weighted variation.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Carmona and Hu · Comets, Shiga and Yoshida · Comets**. Endpoint overlap and disorder. Carmona and Hu (2002), p. 433 and Proposition 5.1, (5.1)–(5.3), p. 444 · Comets, Shiga and Yoshida, Theorem 2.1 and Corollary 2.2, pp. 708–709 · math/0603390v1, Theorem 6.2 and Corollary 6.3, pp. 16–17. Comparison of endpoint conventions. For simple symmetric walk and standard Gaussian disorder at positive inverse temperature, Carmona and Hu characterize weak disorder by almost sure summability of the weighted endpoint overlaps. Each term uses its own terminal time. Comets, Shiga and Yoshida use the predictive endpoint before applying the current weights. Comets defines localization by a positive lower limit of averages of the largest predictive mass. The predictive overlap lies between the square of that mass and the mass itself. Weighted endpoints and uniform estimates over later horizons require separate arguments.

- Philippe Carmona, Yueyun Hu · [On the partition function of a directed polymer in a Gaussian random environment](https://doi.org/10.1007/s004400200213) · [Probability Theory and Related Fields 124(3) (2002), 431–457](https://doi.org/10.1007/s004400200213) · [Article text](https://link.springer.com/content/pdf/10.1007/s004400200213.pdf) · [Passage](https://link.springer.com/article/10.1007/s004400200213)

- Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · [author manuscript dated 24 July 2002](https://www.math.nagoya-u.ac.jp/~noby/pdf/csy.pdf) · [Passage](https://doi.org/10.3150/bj/1066223275)

- Francis Comets · [Weak disorder for low dimensional polymers: The model of stable laws](https://www.math-mprf.org/journal/articles/id1139/) · [Markov Processes and Related Fields 13(4) (2007), 681–696](https://www.math-mprf.org/journal/articles/id1139/) · [arXiv math/0603390v1](https://arxiv.org/pdf/math/0603390v1) · [Passage](https://arxiv.org/pdf/math/0603390v1#page=16)

## Proof idea

Fix the visit time. As the terminal time increases, the supremum over sites of the visit probabilities multiplied by the normalized partition function is a nonnegative submartingale. The visit estimate and convergence of the partition functions in mean make its expectations uniformly small for late visit times. Apply the maximal inequality. The almost sure positive limit controls small denominators uniformly over later terminal times. Since visit probabilities are bounded by one, convergence in probability of their supremum gives convergence in mean.

## Lean implementation

The library uses earlier endpoint, predictive overlap and layer removal calculations.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/delocalization.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder.json)
