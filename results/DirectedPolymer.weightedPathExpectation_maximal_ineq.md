# Theorem 17.30 · Maximal inequality for weighted expectations of a centered function of the increments

[Numbered index](../numbers.html#n17.30) · [DP, Theorem 17.30]

Reader’s guide · Invariance principles and Brownian motion · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.weightedPathExpectation_maximal_ineq
```

[Dependency map](../maps/DirectedPolymer.weightedPathExpectation_maximal_ineq.html) · [Text](../maps/DirectedPolymer.weightedPathExpectation_maximal_ineq.md) · [Data](../maps/DirectedPolymer.weightedPathExpectation_maximal_ineq.json)

## Mathematical statement

**Assumptions**

The independent nonnegative site weights are integrable with mean one. The measurable function takes values in [0,1].

For a measurable function with values in [0,1], subtract its reference mean times the partition function from its unnormalized weighted integral at each time. Fix 0 ≤ m ≤ N and u > 0. Multiply the probability that the absolute difference reaches u by time N by u. The product is bounded by the sum of two mean absolute changes. The first is the change in the partition function from m to N. The second is the change in the function when the first m increments are replaced by independent copies under the reference law.

## Comparison with the literature

**Related argument**

The maximal inequality concerns weighted expectations of a centered function on a fixed finite segment. Weak disorder enters a later convergence step.

[Compare by topic](../comparisons.html#n17.30)

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Each factor is the site weight at the arrival time and position of the step.
- The weights at different sites and times are independent. Their distributions may differ.

## Scope

- This estimate concerns the weighted integral before division by the random partition function.
- Taking the supremum over horizons inside the probability or expectation is the extra maximal estimate in this formulation.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.AlmostSureInvariance.A1

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.AlmostSureInvariance
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem weightedPathExpectation_maximal_ineq : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (w : (ℕ+ × LatticeSite d) → Ω → ℝ) (hIndep : iIndepFun w P)
  (hInt : ∀ j, Integrable (w j) P) (hPos : ∀ j, ∀ᵐ η ∂P, 0 ≤ w j η)
  (hMean : ∀ j, (∫ η, w j η ∂P) = 1) (x : LatticeSite d)
  (m N : ℕ) (hmN : m ≤ N)
    (F : (ℕ → LatticeSite d) → ℝ) (hF : Measurable F)
    (hb : ∀ b, F b ∈ Set.Icc (0 : ℝ) 1),
  let R := referenceWalkIncrementLaw p
  let W := fun η n f => weightedPathExpectation p (fun j => w j η) x n f
  ∀ u : ℝ, 0 < u →
    ENNReal.ofReal u *
      P {η | ∃ n : ℕ, n ≤ N ∧
        u ≤ |W η n F - (∫ b, F b ∂R) * W η n (fun _ => 1)|} ≤
    ENNReal.ofReal ((∫ η, |W η N (fun _ => 1) - W η m (fun _ => 1)| ∂P) +
      ∫ z, |F z.1 - F (fun i => if i < m then z.2 i else z.1 i)| ∂(R.prod R))
)
```

## Related results

- [Theorem 17.31 · Vanishing expected supremum of the error in polymer expectations under weak disorder for bounded functions asymptotically insensitive in mean to initial increments](../results/DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_mean_sup.md) · Invariance principles and Brownian motion
- [Theorem 17.1 · Finite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.2 · Infinite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.3 · Almost sure Brownian limit of finite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · Invariance principles and Brownian motion

## Cite this result

[DP, Theorem 17.30] · `\cite[Theorem~17.30]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 17.30 in the bibliography](../bibliography.html?q=17.30)

- [Hubert Lacoin · Proposition 1.2, (1.7), p. 3, and Lemma 2.1, (2.1), p. 4 (Lac25)](../bibliography.html#Lac25-sh)

A maximal inequality controls centered weighted functions of the path through a fixed finite time. Weak disorder and summability of errors are used in later results.

**Maximal estimate comparison** · Hubert Lacoin · [A short proof of diffusivity for the directed polymers in the weak disorder phase](https://doi.org/10.1214/25-ecp693) · [Electronic Communications in Probability 30 (2025), paper 42, 1–6](https://doi.org/10.1214/25-ecp693) · Published text · [arXiv 2410.07068v2](https://arxiv.org/pdf/2410.07068v2)

Published version · Proposition 1.2, (1.7), p. 3, and Lemma 2.1, (2.1), p. 4 · arXiv 2410.07068v2 · Proposition 1.2, (2), p. 2, and Lemma 2.1, (3), p. 3 · The comparison is (1.7) in the journal and (2) in the preprint. The mean is taken before maximizing.

In (1.7) the supremum over terminal times is outside the expectation. An expected maximum over terminal times needs a maximal estimate. The order of operations matters even for bounded functions.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Comets and Yoshida · Lacoin · Comets and Liu**. Diffusivity, maximal estimates and rates. Comets and Yoshida, Theorem A, p. 1748, and Theorem 5.1, p. 1759 · Lacoin, Lemma 2.1, p. 4 · Comets and Liu, Proposition 2.1, p. 317. Comparison from the recorded source review. Comets and Yoshida give a collective historical account of the almost sure limit under the strict second-moment condition in Theorem A. Their Theorem 5.1 gives convergence in probability for each fixed bounded continuous function under weak disorder. The almost sure arguments here need additional estimates or summability.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

- Hubert Lacoin · [A short proof of diffusivity for the directed polymers in the weak disorder phase](https://doi.org/10.1214/25-ecp693) · [Electronic Communications in Probability 30 (2025), paper 42, 1–6](https://doi.org/10.1214/25-ecp693) · [arXiv 2410.07068v2](https://arxiv.org/pdf/2410.07068v2) · [Passage](https://doi.org/10.1214/25-ecp693)

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

## Proof idea

As disorder layers are revealed, the centered weighted integral is a martingale because future weights are independent of the past and have mean one. Its absolute value is a submartingale. The maximal inequality bounds the threshold times the crossing probability by the mean absolute error at the terminal time. At that time apply the comparison obtained by replacing the first m increments independently.

## Lean implementation

This estimate uses the maximal inequality and the library’s comparison for weighted path expectations.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/paths-limit.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.weightedPathExpectation_maximal_ineq.json)
