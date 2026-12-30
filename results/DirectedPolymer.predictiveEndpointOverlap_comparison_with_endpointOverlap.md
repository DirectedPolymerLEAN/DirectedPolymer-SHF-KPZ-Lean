# Theorem 6.1 · Predictive and endpoint overlap at successive times

[Numbered index](../numbers.html#n6.1) · [DP, Theorem 6.1]

Reader’s guide · Visits and overlap · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.EndpointOverlapAndWeakDisorder
#check DirectedPolymer.predictiveEndpointOverlap_comparison_with_endpointOverlap
```

[Dependency map](../maps/DirectedPolymer.predictiveEndpointOverlap_comparison_with_endpointOverlap.html) · [Text](../maps/DirectedPolymer.predictiveEndpointOverlap_comparison_with_endpointOverlap.md) · [Data](../maps/DirectedPolymer.predictiveEndpointOverlap_comparison_with_endpointOverlap.json)

## Mathematical statement

**Assumptions**

All site weights are strictly positive. For the specified starting point and time interval, the partition function with free endpoint must be finite.

Take any positive site weights with finite point-to-plane partition function from (m,x) to n ≥ m. The endpoint overlap R_(n,n) is the sum of the squared endpoint probabilities at time n. The predictive overlap I_(n+1) is the corresponding sum after one more walk step, before applying the weights at time n + 1. Let q be the probability that two independent increments agree. Then q > 0 and q R_(n,n) ≤ I_(n+1) ≤ R_(n,n), with the probabilities here computed from (m,x). This includes n = m.

## Comparison with the literature

**Deduction**

Carmona and Hu give both overlap bounds for simple symmetric walk. For general increments the lower factor is the probability that two independent increments agree. The upper factor remains one.

**Outstanding reference question**

- Check the passage in the published edition before quoting its numbering there.

[Compare by topic](../comparisons.html#n6.1)

## Setting and notation

- The walk has independent increments with a common law on the integer lattice. The polymer law reweights its paths by the product of the site weights at successive arrivals.

## Scope

- The constant q depends only on the step law. This is a deterministic comparison. No nondegeneracy assumption on the weights is needed.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.EndpointOverlapAndWeakDisorder.A1

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.EndpointOverlapAndWeakDisorder
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem predictiveEndpointOverlap_comparison_with_endpointOverlap : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
  (h : pointToPlanePartitionFunction p w m n hmn x ≠ ∞),
  let q := ∑' z : LatticeSite d, (p z).toReal ^ 2
  let R := expectedIntervalOverlap p w m n hmn x h n n hmn le_rfl le_rfl
  let I := predictiveEndpointOverlap p w m (n + 1) (Nat.lt_succ_of_le hmn) x h
  0 < q ∧ q * R ≤ I ∧ I ≤ R
)
```

## Related results

- [Theorem 1.2 · Endpoint distribution of a finite polymer](../results/DirectedPolymer.polymerMeasure_endpoint_probability.md) · Paths and partition functions
- [Definition 4.27 · Predictive endpoint distribution](../results/DirectedPolymer.predictiveEndpointProbability.md) · Second moments and convergence
- [Definition 4.28 · Predictive endpoint overlap](../results/DirectedPolymer.predictiveEndpointOverlap.md) · Second moments and convergence
- [Theorem 4.30 · Partition function ratio after adding one layer](../results/DirectedPolymer.normalizedPointToPlane_ratio_eq_predictive_weighted_mean.md) · Second moments and convergence
- [Theorem 5.19 · Interval overlap of two independent polymer paths](../results/DirectedPolymer.expectedIntervalOverlap_eq_two_independent_polymer_paths.md) · Free energy and critical points
- [Definition 5.13 · Expected overlap on a time interval](../results/DirectedPolymer.expectedIntervalOverlap.md) · Free energy and critical points
- [Theorem 4.33 · Finite-volume free energy and predictive overlap](../results/DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds.md) · Second moments and convergence
- [Theorem 6.4 · Almost sure summability of endpoint and predictive overlaps on the event W∞ > 0](../results/DirectedPolymer.summable_endpointOverlap_of_positive_partitionFunction_limit_ae.md) · Visits and overlap

## Cite this result

[DP, Theorem 6.1] · `\cite[Theorem~6.1]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 6.1 in the bibliography](../bibliography.html?q=6.1)

- [Philippe Carmona, Yueyun Hu · Equations (5.7)–(5.9) (CH02)](../bibliography.html#CH02-r3)
- [Francis Comets · pp. 7 and 16 · (2.8)–(2.9) and the definition before (6.26) (Com07)](../bibliography.html#Com07-sa)
- [Francis Comets, Tokuzo Shiga, Nobuo Yoshida · (2.1) and Theorem 2.1, (2.2)–(2.3), p. 708, Remark 2.1, p. 709, and (3.8)–(3.11), pp. 712–713 (CSY03)](../bibliography.html#CSY03-si)

One more walk step convolves the endpoint law with the increment law. Jensen’s inequality bounds the predictive overlap above by the endpoint overlap. Keeping only the diagonal terms in the square gives the lower bound. Its coefficient is the probability that two independent increments agree.

**Predictive overlap** · Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · Published text · [author manuscript dated 24 July 2002](https://www.math.nagoya-u.ac.jp/~noby/pdf/csy.pdf)

Published version · (2.1) and Theorem 2.1, (2.2)–(2.3), p. 708, Remark 2.1, p. 709, and (3.8)–(3.11), pp. 712–713 · author manuscript dated 24 July 2002 · Theorem 1.1, (1.11)–(1.13), p. 4, Remark 1.1, p. 5, and (2.8)–(2.11), p. 9 · The results and estimates have moved to Sections 2 and 3 of the journal article. The overlap still uses the weights through the preceding time.

The source uses simple symmetric walk, nonzero inverse temperature and all exponential moments. It compares the sum of predictive overlaps with the negative logarithm and credits Carmona and Hu for Gaussian disorder. Passing to terminal endpoint probabilities requires another comparison.

**Predictive endpoint convention** · Francis Comets · [Weak disorder for low dimensional polymers: The model of stable laws](https://www.math-mprf.org/journal/articles/id1139/) · [Markov Processes and Related Fields 13(4) (2007), 681–696](https://www.math-mprf.org/journal/articles/id1139/) · [Passage checked in arXiv math/0603390v1](https://arxiv.org/pdf/math/0603390v1)

pp. 7 and 16 · (2.8)–(2.9) and the definition before (6.26) · Use the numbering of arXiv math/0603390v1 only. The published passage remains to be checked.

Comets computes a meeting at time n using weights through n − 1. The library compares that prediction with the weighted endpoint one step earlier by convolution. The two bounds hold for arbitrary positive weights with the stated finiteness assumption.

**Both overlap bounds for simple symmetric walk** · Philippe Carmona, Yueyun Hu · [On the partition function of a directed polymer in a Gaussian random environment](https://doi.org/10.1007/s004400200213) · [Probability Theory and Related Fields 124(3) (2002), 431–457](https://doi.org/10.1007/s004400200213) · [Article text](https://link.springer.com/content/pdf/10.1007/s004400200213.pdf#page=15)

(5.7)–(5.9), p. 445

For simple symmetric walk in standard Gaussian disorder at positive inverse temperature the lower and upper factors are 1/(2d) and 1. The library allows general increments and positive weights whenever the required partition function is finite.

**Source status** · The preprint locations have been checked in the indicated versions. Published numbering is unconfirmed for those passages.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**F. Comets, T. Shiga and N. Yoshida**. Directed polymers in a random environment: path localization and strong disorder. Bernoulli 9(4) · (2.1), Theorem 2.1 and Corollary 2.2, pp. 708–709 · Lemma 3.1 and (3.8)–(3.11), pp. 711–713. Pilot comparison. The lemma treats a finite family of independent identically distributed positive, nonconstant mean-one variables, with a finite third moment and square-integrable log. The proof relates the predictable log decrement to an overlap before the new layer. The countable estimates with possibly different laws, the explicit lower bound and uniform interval comparison require additional arguments. In (2.1) the weights run through the previous time. Theorem 2.1 uses this prediction in (2.2)–(2.3).

- Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · [author manuscript dated 24 July 2002](https://www.math.nagoya-u.ac.jp/~noby/pdf/csy.pdf) · [Passage](https://doi.org/10.3150/bj/1066223275)

**F. Comets**. Weak disorder for low dimensional polymers: The model of stable laws. math/0603390v1 · (2.4) and (2.8), pp. 5, 7 · Theorem 6.2 (6.26)–(6.27) and Corollary 6.3, pp. 16–17. Passage checked. Comets assumes a walk in the domain of attraction of a full-dimensional stable law and nonconstant disorder with all exponential moments. A meeting at time n uses weights through n − 1. For β ≠ 0, (6.26) identifies divergence of the predictive overlap sum with a zero limit of the normalized partition function. When that limit is almost surely zero, (6.27) compares the partial sums with the negative logarithm for all sufficiently large times. Corollary 6.3 uses the largest predictive mass. The library also treats weighted endpoints by a separate convolution estimate.

- Francis Comets · [Weak disorder for low dimensional polymers: The model of stable laws](https://www.math-mprf.org/journal/articles/id1139/) · [Markov Processes and Related Fields 13(4) (2007), 681–696](https://www.math-mprf.org/journal/articles/id1139/) · [arXiv math/0603390v1](https://arxiv.org/pdf/math/0603390v1) · [Passage](https://arxiv.org/pdf/math/0603390v1#page=16)

## Proof idea

Convolve the endpoint distribution with the one-step increment law. Jensen’s inequality gives the upper bound after summing over sites. For the lower bound, retain the diagonal terms when squaring the convolution. Their coefficient is the probability that two independent increments agree.

## Lean implementation

The Lean proof uses the convolution formula for fixed positive weights and the collision probability for one step. This comparison requires no martingale argument.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/overlap.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.predictiveEndpointOverlap_comparison_with_endpointOverlap.json)
