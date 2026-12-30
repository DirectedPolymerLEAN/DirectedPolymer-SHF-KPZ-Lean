# Theorem 17.31 · Vanishing expected supremum of the error in polymer expectations under weak disorder for bounded functions asymptotically insensitive in mean to initial increments

[Numbered index](../numbers.html#n17.31) · [DP, Theorem 17.31]

Reader’s guide · Invariance principles and Brownian motion · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_mean_sup
```

[Dependency map](../maps/DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_mean_sup.html) · [Text](../maps/DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_mean_sup.md) · [Data](../maps/DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_mean_sup.json)

## Mathematical statement

**Assumptions**

Fix the starting site and an admissible inverse temperature. The disorder variables at the space-time sites are independent and have the same law.

Assume weak disorder. For each n, let Fₙ be a measurable function of the walk increments. Assume these functions are uniformly bounded. Suppose that replacing any fixed number of initial increments by independent copies changes Fₙ by an amount that tends to zero in mean absolute value under the reference walk law as n increases. For each environment, take the supremum over all finite terminal times of the absolute difference between the polymer and random walk expectations of Fₙ. As n tends to infinity, the expectation of this supremum over the disorder tends to zero.

## Comparison with the literature

**Uniformity · Stronger conclusion**

In weak disorder the expected supremum over all finite horizons controls the error at any deterministic horizon. This strengthens Theorem 17.14 for the same uniformly bounded functions satisfying the replacement condition.

[Lacoin (2025) · Proposition 1.2, equation (1.7)](https://doi.org/10.1214/25-ecp693)

For simple walk, Lacoin considers events determined by later increments. He first averages the absolute error conditional on survival, then takes the supremum over events and terminal times. In weak disorder, for a uniformly bounded sequence of functions satisfying the replacement condition, the library takes the supremum over terminal times before averaging. This gives the estimate of Theorem 17.14 as a consequence.

[Compare by topic](../comparisons.html#n17.31)

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Each factor is the site weight at the arrival time and position of the step.
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- The supremum ranges over all finite terminal times, including those smaller than the index of the function.
- Take the supremum over terminal times separately in each environment. Its expectation bounds the supremum of the expectations.
- Taking the supremum over horizons inside the probability or expectation is the extra maximal estimate in this formulation.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.AlmostSureInvariance.A2

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.AlmostSureInvariance
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem polymerExpectation_sub_referenceWalk_tendsto_mean_sup : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x),
  let w := fun η j => (normalizedGibbsFactor ν β hExp (fun l => ω l η) j).val
  let R := referenceWalkIncrementLaw p
  ∀ (F : ℕ → (ℕ → LatticeSite d) → ℝ) (hF : ∀ n, Measurable (F n))
    (hBound : ∃ C : ℝ, ∀ n b, |F n b| ≤ C)
    (hReplace : ∀ m : ℕ, Tendsto (fun n =>
      ∫ z, |F n z.1 - F n (fun i => if i < m then z.2 i else z.1 i)| ∂(R.prod R)) atTop (𝓝 0)),
    let error := fun n η => ⨆ N : ℕ, ENNReal.ofReal
      |polymerExpectation p (w η) x N (F n) - (∫ b, F n b ∂R)|
    (∀ n : ℕ, AEMeasurable (error n) P) ∧
    Tendsto (fun n => ∫⁻ η, error n η ∂P) atTop (𝓝 0)
)
```

## Related results

- [Theorem 17.30 · Maximal inequality for weighted expectations of a centered function of the increments](../results/DirectedPolymer.weightedPathExpectation_maximal_ineq.md) · Invariance principles and Brownian motion
- [Theorem 17.32 · Brownian limit with vanishing mean of the maximal error over terminal times](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup.md) · Invariance principles and Brownian motion
- [Theorem 17.1 · Finite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.2 · Infinite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.3 · Almost sure Brownian limit of finite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · Invariance principles and Brownian motion

## Cite this result

[DP, Theorem 17.31] · `\cite[Theorem~17.31]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

### Citing the comparison

In weak disorder, for uniformly bounded functions satisfying the initial increment replacement condition, we use convergence of the expected supremum of the errors [DP, Theorem 17.31]. Compare the order of the supremum and expectation for events determined by later increments in Lacoin (2025, Proposition 1.2, equation (1.7)).

~~~tex
In weak disorder, for uniformly bounded functions satisfying the initial increment replacement condition, we use convergence of the expected supremum of the errors~\cite[Theorem~17.31]{DirectedPolymer010}. Compare the order of the supremum and expectation for events determined by later increments in Lacoin~\cite[Proposition 1.2, equation (1.7)]{Lacoin2025}.
~~~

[Paper and library BibTeX](../citations/theorem-17.31.bib)

## Mathematical sources

[Find Theorem 17.31 in the bibliography](../bibliography.html?q=17.31)

- [Francis Comets, Quansheng Liu · §2.1, Proposition 2.1, (17)–(19), p. 317 (CL17)](../bibliography.html#CL17-sh)
- [Francis Comets, Nobuo Yoshida · § 5 · (5.1)–(5.3) (CY06)](../bibliography.html#r-scale)
- [Hubert Lacoin · Proposition 1.2, (1.7), p. 3, and Lemma 2.1, (2.1), p. 4 (Lac25)](../bibliography.html#Lac25-sh)

The weak-disorder comparison is strengthened to a bound on the expectation of a supremum over horizons. This mode of convergence alone gives no almost sure limit along the full sequence.

**Comparison** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

Theorem 5.1, (5.2) and Remark 5.1, p. 1759

Check the simple symmetric reference law and the moment assumptions before transferring a result.

**Maximal estimate comparison** · Hubert Lacoin · [A short proof of diffusivity for the directed polymers in the weak disorder phase](https://doi.org/10.1214/25-ecp693) · [Electronic Communications in Probability 30 (2025), paper 42, 1–6](https://doi.org/10.1214/25-ecp693) · Published text · [arXiv 2410.07068v2](https://arxiv.org/pdf/2410.07068v2)

Published version · Proposition 1.2, (1.7), p. 3, and Lemma 2.1, (2.1), p. 4 · arXiv 2410.07068v2 · Proposition 1.2, (2), p. 2, and Lemma 2.1, (3), p. 3 · The comparison is (1.7) in the journal and (2) in the preprint. The mean is taken before maximizing.

In (1.7) the supremum over terminal times is outside the expectation. An expected maximum over terminal times needs a maximal estimate. The order of operations matters even for bounded functions.

**Rate comparison** · Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2)

Published version · §2.1, Proposition 2.1, (17)–(19), p. 317 · arXiv 1605.05108v2 · pp. 2–6 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (18)–(19) · The article and the earlier copy agree on the time convention. The initial meeting is counted in both.

The squared error estimate is for simple symmetric walk under a stronger restriction. This comparison concerns the partition function. The maximal estimates and the path limits use separate arguments.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Comets and Yoshida · Lacoin · Comets and Liu**. Diffusivity, maximal estimates and rates. Comets and Yoshida, Theorem A, p. 1748, and Theorem 5.1, p. 1759 · Lacoin, Lemma 2.1, p. 4 · Comets and Liu, Proposition 2.1, p. 317. Comparison from the recorded source review. Comets and Yoshida give a collective historical account of the almost sure limit under the strict second-moment condition in Theorem A. Their Theorem 5.1 gives convergence in probability for each fixed bounded continuous function under weak disorder. The almost sure arguments here need additional estimates or summability.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

- Hubert Lacoin · [A short proof of diffusivity for the directed polymers in the weak disorder phase](https://doi.org/10.1214/25-ecp693) · [Electronic Communications in Probability 30 (2025), paper 42, 1–6](https://doi.org/10.1214/25-ecp693) · [arXiv 2410.07068v2](https://arxiv.org/pdf/2410.07068v2) · [Passage](https://doi.org/10.1214/25-ecp693)

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

## Proof idea

If the expected supremum stayed above a positive level along a subsequence, choose successively a long initial segment and a late index from that subsequence. Make the mean partition function error small by the first choice and the mean replacement error small by the second, with both series summable. The almost sure comparison then gives convergence uniformly over terminal times along the selected indices. Bounded convergence contradicts the positive lower bound.

## Lean implementation

The library combines its transfer estimates with its proof of the reference walk limit. See the Donsker implementation credit for the tightness argument.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/paths-limit.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_mean_sup.json)
