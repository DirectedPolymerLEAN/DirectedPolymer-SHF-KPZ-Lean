# Theorem 17.34 · Almost sure Brownian limit of finite-volume polymer laws under a polynomial L¹ rate for Wₙ

[Numbered index](../numbers.html#n17.34) · [DP, Theorem 17.34]

Reader’s guide · Invariance principles and Brownian motion · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_rate
```

[Dependency map](../maps/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_rate.html) · [Text](../maps/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_rate.md) · [Data](../maps/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_rate.json)

## Mathematical statement

**Assumptions**

Each coordinate of one step has finite second moment. No invertibility of its covariance matrix is required. For some positive a and C the mean absolute error of W_m relative to W∞ is at most C times m to the power −a for every positive m.

Assume the stated power bound for the mean absolute error of the partition function. Almost surely, for every bounded continuous function on path space, its expectation under the finite-volume polymer law on the rescaled paths converges to its Brownian expectation as n tends to infinity. The covariance of the Brownian motion per unit time is the covariance of one increment. For each such function the convergence is uniform over all terminal times N ≥ n.

## Comparison with the literature

**Different hypotheses or conclusions · Uniformity**

The additional polynomial rate in mean for the partition function gives almost sure convergence along the full sequence. The convergence is uniform over later horizons for each fixed bounded continuous function.

[Lacoin (2025) · Theorem 1.1 and Section 1.3](https://doi.org/10.1214/25-ecp693)

Lacoin obtains convergence in probability and almost sure convergence along a subsequence. The additional polynomial rate in mean for the partition function here permits almost sure convergence along the full sequence. For each fixed bounded continuous function the convergence is uniform over later terminal times.

[Compare by topic](../comparisons.html#n17.34)

## Setting and notation

- Observe the first n steps. Subtract the mean displacement, interpolate linearly and divide by √n. The topology on continuous paths on [0,1] is uniform convergence.
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.
- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.

## Scope

- One event works for all bounded continuous functions. The cutoff for the error may depend on the function and the environment.
- For each fixed function the error is uniform over finite horizons at least as long as the observed segment.
- The almost sure conclusion adds a quantitative step to the usual convergence in probability.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.AlmostSureInvariance.B2

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.AlmostSureInvariance
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_rate : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (h₂ : ∀ i : Fin d.val, MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure)
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  let W := fun (n : ℕ) η =>
    (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 n (Nat.zero_le n) x).toReal
  let Wlim := fun η =>
    (normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x).toReal
  (∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ m : ℕ+,
      (∫⁻ η, ENNReal.ofReal |W (m : ℕ) η - Wlim η| ∂P) ≤
        ENNReal.ofReal (C * Real.rpow (m : ℝ) (-a))) →
  let w := fun η j => (normalizedGibbsFactor ν β hExp (fun l => ω l η) j).val
  let c := fun i : Fin d.val => ∫ z : LatticeSite d, (z i : ℝ) ∂p.toMeasure
  ∀ (μ : ProbabilityMeasure C(Set.Icc (0 : ℝ) 1, Fin d.val → ℝ))
    (hμ : IsBrownianMotionLaw (referenceWalkCovariance p h₂) μ),
    ∀ᵐ η ∂P, ∀ f : (C(Set.Icc (0 : ℝ) 1, Fin (d : ℕ) → ℝ)) →ᵇ ℝ,
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n ≤ N →
        |polymerExpectation p (w η) x N
          (fun b => f (rescaledWalkPath c (fun j => Real.sqrt j) n b)) -
          (∫ y, f y ∂(μ : Measure _))| < ε
)
```

## Related results

- [Theorem 17.35 · Almost sure Brownian limit of infinite-volume polymer laws under a polynomial L¹ rate for Wₙ](../results/DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_rate.md) · Invariance principles and Brownian motion
- [Theorem 17.3 · Almost sure Brownian limit of finite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · Invariance principles and Brownian motion
- [Theorem 17.37 · Almost sure Brownian limit of infinite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · Invariance principles and Brownian motion
- [Theorem 17.32 · Brownian limit with vanishing mean of the maximal error over terminal times](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup.md) · Invariance principles and Brownian motion
- [Theorem 17.1 · Finite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.2 · Infinite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.24 · Existence and uniqueness of the Brownian limit law](../results/DirectedPolymer.existsUnique_brownianMotionLaw_referenceWalkCovariance.md) · Invariance principles and Brownian motion
- [Definition 17.20 · Brownian motion with a prescribed covariance matrix](../results/DirectedPolymer.IsBrownianMotionLaw.md) · Invariance principles and Brownian motion

## Cite this result

[DP, Theorem 17.34] · `\cite[Theorem~17.34]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

### Citing the comparison

Under the additional polynomial rate in mean for the partition function we use the almost sure finite-volume limit along the full sequence [DP, Theorem 17.34]. Compare the subsequence argument in Lacoin (2025, Theorem 1.1 and Section 1.3).

~~~tex
Under the additional polynomial rate in mean for the partition function we use the almost sure finite-volume limit along the full sequence~\cite[Theorem~17.34]{DirectedPolymer010}. Compare the subsequence argument in Lacoin~\cite[Theorem 1.1 and Section 1.3]{Lacoin2025}.
~~~

[Paper and library BibTeX](../citations/theorem-17.34.bib)

## Mathematical sources

[Find Theorem 17.34 in the bibliography](../bibliography.html?q=17.34)

- [Francis Comets, Quansheng Liu · §2.1, Proposition 2.1, (17)–(19), p. 317 (CL17)](../bibliography.html#CL17-sh)
- [Francis Comets, Nobuo Yoshida · Theorem A and § 5 (CY06)](../bibliography.html#r-as)
- [Hubert Lacoin · Theorem 1.1, (1.3), §1.3, (1.5)–(1.6), p. 2, and Lemma 2.1, p. 4 (Lac25)](../bibliography.html#Lac25-sb)

Pass from summable errors to almost sure convergence. A rate of approximation of the partition function supplies such errors along the chosen sequence. The second-moment regime provides a separate way to obtain the rate.

**Comparison** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

Theorem 5.1, (5.2) and Remark 5.1, p. 1759

Check the simple symmetric reference law and the moment assumptions before transferring a result.

**Mode of convergence** · Hubert Lacoin · [A short proof of diffusivity for the directed polymers in the weak disorder phase](https://doi.org/10.1214/25-ecp693) · [Electronic Communications in Probability 30 (2025), paper 42, 1–6](https://doi.org/10.1214/25-ecp693) · Published text · [arXiv 2410.07068v2](https://arxiv.org/pdf/2410.07068v2)

Published version · Theorem 1.1, (1.3), §1.3, (1.5)–(1.6), p. 2, and Lemma 2.1, p. 4 · arXiv 2410.07068v2 · Theorem 1.1 and §1.3, p. 2, and Lemma 2.1, p. 3 · Both versions give the almost sure conclusion along a subsequence.

Lacoin obtains convergence in probability and then almost sure convergence along a subsequence. The full-sequence assertions here require an additional rate or summability argument. The transfer method alone gives no such rate.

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

Choose a sequence of observation lengths growing as an integer power so the maximal and replacement error bounds are summable. Borel–Cantelli and a countable family of bounded Lipschitz functions give weak convergence on one event of probability one. Rescaling between consecutive lengths gives the full sequence. Allowing arbitrary choices of terminal times yields uniformity for each fixed function.

## Lean implementation

The library combines its transfer estimates with its proof of the reference walk limit. See the Donsker implementation credit for the tightness argument.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/paths-limit.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_rate.json)
