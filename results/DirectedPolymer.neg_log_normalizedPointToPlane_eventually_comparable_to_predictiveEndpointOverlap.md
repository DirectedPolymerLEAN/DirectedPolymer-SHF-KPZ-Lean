# Theorem 6.6 · Cumulative predictive overlap and the negative logarithm of Wₙ

[Numbered index](../numbers.html#n6.6) · [DP, Theorem 6.6]

Reader’s guide · Visits and overlap · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.EndpointOverlapAndWeakDisorder
#check DirectedPolymer.neg_log_normalizedPointToPlane_eventually_comparable_to_predictiveEndpointOverlap
```

[Dependency map](../maps/DirectedPolymer.neg_log_normalizedPointToPlane_eventually_comparable_to_predictiveEndpointOverlap.html) · [Text](../maps/DirectedPolymer.neg_log_normalizedPointToPlane_eventually_comparable_to_predictiveEndpointOverlap.md) · [Data](../maps/DirectedPolymer.neg_log_normalizedPointToPlane_eventually_comparable_to_predictiveEndpointOverlap.json)

## Mathematical statement

**Assumptions**

Take independent field coordinates with common law ν, admissible β and normalized weight Y not almost surely one. Use a fixed starting site at time zero. The endpoint overlap at n is the sum of the squared probabilities of the endpoint under the polymer law ending at n. Its prediction for n + 1 takes one further walk step before using the next weights.

Assume Y and the negative part of log Y are square integrable. Almost surely on the event W∞ = 0, for all sufficiently large N, −log W_(N) lies between positive multiples of the sum of Iₙ from 1 to N. The constants depend only on β and the disorder law. The starting time of the bounds may depend on the environment.

## Comparison with the literature

**Different hypotheses or conclusions**

The direction of the implication matters in the product criterion. Passing between predictive and weighted endpoint overlaps requires an additional comparison.

**Outstanding reference question**

- Check the passage in the published edition before quoting its numbering there.

[Compare by topic](../comparisons.html#n6.6)

## Setting and notation

- In the exponential model ν is the one-site law. An admissible β has finite E[exp(βω)]. Write λ(β) = log E[exp(βω)] and Y = exp(βω − λ(β)) for a normalized weight.
- Wₙ is the normalized partition function over n arrivals from the specified start, with free endpoint. Expectations of Wₙ are taken over the field. W∞ denotes its limit when it exists. Lean uses a lower limit.
- The prediction for time n + 1 adds one walk increment to the endpoint at n before weighting the next layer. Each overlap sums the squared probabilities of the corresponding law.

## Scope

- For the three random statements the normalized weight Y is not almost surely one. In a formula at an exceptional infinite previous normalizer Lean uses a zero value. Each series is taken over time.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.EndpointOverlapAndWeakDisorder.A4

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.EndpointOverlapAndWeakDisorder
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem neg_log_normalizedPointToPlane_eventually_comparable_to_predictiveEndpointOverlap : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν),
  let Y : ℝ → ℝ := fun r => (normalizedDisorderWeight ν β hExp r).val
  (¬ (∀ᵐ r ∂ν, Y r = 1)) →
  Integrable (fun r => Y r ^ 2) ν →
  Integrable (fun r => (max 0 (-Real.log (Y r))) ^ 2) ν →
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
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
  let W : ℕ → Ω → ℝ := fun n η =>
    (normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η)
      0 n (Nat.zero_le n) x).toReal
  let Wlim : Ω → ℝ≥0∞ := fun η =>
    normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x
  ∀ᵐ η ∂P, Wlim η = 0 →
    ∀ᶠ N : ℕ in atTop,
      c * (∑ n ∈ Finset.range N, I n η) ≤ -Real.log (W N η) ∧
      -Real.log (W N η) ≤ C * (∑ n ∈ Finset.range N, I n η)
)
```

## Related results

- [Definition 4.27 · Predictive endpoint distribution](../results/DirectedPolymer.predictiveEndpointProbability.md) · Second moments and convergence
- [Definition 4.28 · Predictive endpoint overlap](../results/DirectedPolymer.predictiveEndpointOverlap.md) · Second moments and convergence
- [Theorem 4.33 · Finite-volume free energy and predictive overlap](../results/DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds.md) · Second moments and convergence
- [Theorem 6.5 · Strong disorder and almost sure divergence of the endpoint overlap series](../results/DirectedPolymer.strongDisorder_iff_not_summable_endpointOverlap.md) · Visits and overlap

## Cite this result

[DP, Theorem 6.6] · `\cite[Theorem~6.6]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 6.6 in the bibliography](../bibliography.html?q=6.6)

- [Philippe Carmona, Yueyun Hu · p. 433 and Proposition 5.1, (5.1)–(5.3), p. 444 (CH02)](../bibliography.html#CH02-sd)
- [Francis Comets · Theorem 6.2 (Com07)](../bibliography.html#Com07-r2)
- [Francis Comets, Tokuzo Shiga, Nobuo Yoshida · Theorem 2.1, equations (2.2)–(2.3) (CSY03)](../bibliography.html#CSY03-r2)
- [Nobuo Yoshida · Proposition 2.1.2(a)–(b) (Yos10)](../bibliography.html#Yos10-r1)

The estimate compares the negative logarithm with cumulative predictive overlap in both directions. Yoshida’s corrected product estimate gives a related one-sided bound under its own hypotheses.

**Predictive overlap** · Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · Published text · [author manuscript dated 24 July 2002](https://www.math.nagoya-u.ac.jp/~noby/pdf/csy.pdf)

Published version · (2.1) and Theorem 2.1, (2.2)–(2.3), p. 708, Remark 2.1, p. 709, and (3.8)–(3.11), pp. 712–713 · author manuscript dated 24 July 2002 · Theorem 1.1, (1.11)–(1.13), p. 4, Remark 1.1, p. 5, and (2.8)–(2.11), p. 9 · The results and estimates have moved to Sections 2 and 3 of the journal article. The overlap still uses the weights through the preceding time.

The source uses simple symmetric walk, nonzero inverse temperature and all exponential moments. It compares the sum of predictive overlaps with the negative logarithm and credits Carmona and Hu for Gaussian disorder. Passing to terminal endpoint probabilities requires another comparison.

**Eventual bounds on the negative logarithm** · Francis Comets · [Weak disorder for low dimensional polymers: The model of stable laws](https://www.math-mprf.org/journal/articles/id1139/) · [Markov Processes and Related Fields 13(4) (2007), 681–696](https://www.math-mprf.org/journal/articles/id1139/) · [Passage checked in arXiv math/0603390v1](https://arxiv.org/pdf/math/0603390v1)

pp. 5, 7 and 16 · (2.4), (2.8) and Theorem 6.2 (6.27) · Use the numbering of arXiv math/0603390v1 only. The published passage remains to be checked.

Comets assumes a walk in the domain of attraction of a full-dimensional stable law and nonconstant disorder with all exponential moments. For β ≠ 0 the bounds in (6.27) assume almost sure vanishing. In the library they hold on the event W∞ = 0. Square integrability of the weight and of the negative part of its logarithm suffices. The constants work for all walk laws and starts at fixed disorder law and β.

**Comparison** · Philippe Carmona, Yueyun Hu · [On the partition function of a directed polymer in a Gaussian random environment](https://doi.org/10.1007/s004400200213) · [Probability Theory and Related Fields 124(3) (2002), 431–457](https://doi.org/10.1007/s004400200213) · [Article text](https://link.springer.com/content/pdf/10.1007/s004400200213.pdf)

p. 433 and Proposition 5.1, (5.1)–(5.3), p. 444

The disorder in this comparison is Gaussian.

**One side of the logarithmic bound** · Nobuo Yoshida · [Localization for Linear Stochastic Evolutions](https://doi.org/10.1007/s10955-009-9876-0) · [Journal of Statistical Physics 138 (2010), 598–618](https://doi.org/10.1007/s10955-009-9876-0) · [Corrected text](https://www.math.nagoya-u.ac.jp/~noby/pdf/lseloc.pdf#page=9) · [arXiv 0810.4218v3](https://arxiv.org/pdf/0810.4218v3)

Corrected author copy · Proposition 2.1.2(a)–(b), (2.2)–(2.6), pp. 9–10. Original version on p. 607, proof on pp. 610–611 · arXiv 0810.4218v3 · Proposition 2.1.2(a)–(b), (2.2)–(2.6), pp. 9–10 · Use the corrected author copy, pp. 9–10. Part (a) is unchanged. In part (b) the journal has a third moment hypothesis and 0 < c₃ < 1/4. In corrected (2.5) the conditional second moment of an increment is bounded by c₂ times the conditional expectation of the minimum of its square and its absolute value. The decay rate in (2.6) satisfies 0 < c₃ < 1/(4c₂).

Part (b) bounds the product from above when the predictable quadratic variation diverges. This gives a lower bound on its negative logarithm. The two-sided comparison here uses square integrability of the weight and of the negative part of its logarithm.

**Source status** · The preprint locations have been checked in the indicated versions. Published numbering is unconfirmed for those passages.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**F. Comets, T. Shiga and N. Yoshida**. Directed polymers in a random environment: path localization and strong disorder. Bernoulli 9(4) · (2.1), Theorem 2.1 and Corollary 2.2, pp. 708–709 · Lemma 3.1 and (3.8)–(3.11), pp. 711–713. Pilot comparison. The lemma treats a finite family of independent identically distributed positive, nonconstant mean-one variables, with a finite third moment and square-integrable log. The proof relates the predictable log decrement to an overlap before the new layer. The countable estimates with possibly different laws, the explicit lower bound and uniform interval comparison require additional arguments. In (2.1) the weights run through the previous time. Theorem 2.1 uses this prediction in (2.2)–(2.3).

- Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · [author manuscript dated 24 July 2002](https://www.math.nagoya-u.ac.jp/~noby/pdf/csy.pdf) · [Passage](https://doi.org/10.3150/bj/1066223275)

**F. Comets**. Weak disorder for low dimensional polymers: The model of stable laws. math/0603390v1 · (2.4) and (2.8), pp. 5, 7 · Theorem 6.2 (6.26)–(6.27) and Corollary 6.3, pp. 16–17. Passage checked. Comets assumes a walk in the domain of attraction of a full-dimensional stable law and nonconstant disorder with all exponential moments. A meeting at time n uses weights through n − 1. For β ≠ 0, (6.26) identifies divergence of the predictive overlap sum with a zero limit of the normalized partition function. When that limit is almost surely zero, (6.27) compares the partial sums with the negative logarithm for all sufficiently large times. Corollary 6.3 uses the largest predictive mass. The library also treats weighted endpoints by a separate convolution estimate.

- Francis Comets · [Weak disorder for low dimensional polymers: The model of stable laws](https://www.math-mprf.org/journal/articles/id1139/) · [Markov Processes and Related Fields 13(4) (2007), 681–696](https://www.math-mprf.org/journal/articles/id1139/) · [arXiv math/0603390v1](https://arxiv.org/pdf/math/0603390v1) · [Passage](https://arxiv.org/pdf/math/0603390v1#page=16)

## Proof idea

Decompose the negative logarithm of each successive ratio into its conditional mean and a centered term. The means are comparable to the predictive overlaps. When the partition function tends to zero, the sum of predictive overlaps diverges. The moment bounds make the sum of centered terms negligible relative to this sum.

## Lean implementation

These results use the library’s prediction and weighted-mean estimates together with martingale arguments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/overlap.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.neg_log_normalizedPointToPlane_eventually_comparable_to_predictiveEndpointOverlap.json)
