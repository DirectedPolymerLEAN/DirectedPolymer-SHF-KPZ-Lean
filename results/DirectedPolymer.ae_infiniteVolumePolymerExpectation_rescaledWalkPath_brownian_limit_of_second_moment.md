# Theorem 17.37 · Almost sure Brownian limit of infinite-volume polymer laws in the L² regime

[Numbered index](../numbers.html#n17.37) · [DP, Theorem 17.37]

Reader’s guide · Invariance principles and Brownian motion · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment
```

[Dependency map](../maps/DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.html) · [Text](../maps/DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · [Data](../maps/DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.json)

## Mathematical statement

**Assumptions**

Assume σ(β)² G < 1 and finite second moments of each step coordinate. Use the stated independent disorder law at admissible β.

Assume the strict second-moment condition and finite coordinate second moments of the walk. Fix an infinite-volume polymer law with the prescribed probabilities of finite initial segments. Almost surely, for every bounded continuous function on path space, its expectation under the infinite-volume polymer law on the rescaled paths converges to its Brownian expectation as n tends to infinity. The covariance of the Brownian motion per unit time is the covariance of one increment.

### Compare statements and assumptions

- [Theorem 16.1 · Existence of the infinite-volume polymer measure](../results/DirectedPolymer.exists_infiniteVolumePolymerMeasure.md)
- [Theorem 17.2 · Infinite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md)



## Comparison with the literature

**Different hypotheses or conclusions**

Fix the infinite-volume kernel before discarding an exceptional null set. The almost sure result uses the stated second-moment condition.

**Outstanding reference question**

- Check the original theorems of Bolthausen, Albeverio and Zhou, and Donsker. The journal comparisons with Lacoin and with Comets and Liu have been checked.

[Compare by topic](../comparisons.html#n17.37)

## Setting and notation

- G is the expected number of meetings at positive times for two independent reference walks started together. The variance of one normalized weight is σ(β)².
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.
- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.
- Observe the first n steps. Subtract the mean displacement, interpolate linearly and divide by √n. The topology on continuous paths on [0,1] is uniform convergence.

## Scope

- The strict product condition also covers zero weight variance. The displayed implication is sufficient for the conclusion.
- For the rate, finite coordinate second moments are assumptions on the walk. The variance condition concerns the site weights.
- Fix a measurable kernel of probability measures on increment sequences with the prescribed probabilities of finite initial segments almost surely.
- Comets and Yoshida prove convergence in probability for each fixed bounded continuous function. The almost sure conclusion here uses an additional rate estimate.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.AlmostSureInvariance.C3

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.AlmostSureInvariance
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (h₂ : ∀ i : Fin d.val, MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure)
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p < 1 →
  let c := fun i : Fin d.val => ∫ z : LatticeSite d, (z i : ℝ) ∂p.toMeasure
  ∀ (μ : ProbabilityMeasure C(Set.Icc (0 : ℝ) 1, Fin d.val → ℝ))
    (hμ : IsBrownianMotionLaw (referenceWalkCovariance p h₂) μ)
    (κ : Kernel Ω (ℕ → LatticeSite d)) [IsMarkovKernel κ]
    (hκ : ∀ᵐ η ∂P, ∀ (n : ℕ) (a : PathIncrements d (n - 0)),
      κ η {b | ∀ i : Fin (n - 0), b i.val = a i} =
        infiniteVolumePolymerPrefixProbability p ν β hExp (fun j => ω j η)
          0 n (Nat.zero_le _) x a),
    ∀ᵐ η ∂P, ∀ f : (C(Set.Icc (0 : ℝ) 1, Fin (d : ℕ) → ℝ)) →ᵇ ℝ,
      Tendsto (fun n => ∫ b, f (rescaledWalkPath c (fun j => Real.sqrt j) n b) ∂κ η)
        atTop (𝓝 (∫ y, f y ∂(μ : Measure _)))
)
```

## Related results

- [Theorem 17.34 · Almost sure Brownian limit of finite-volume polymer laws under a polynomial L¹ rate for Wₙ](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_rate.md) · Invariance principles and Brownian motion
- [Theorem 17.35 · Almost sure Brownian limit of infinite-volume polymer laws under a polynomial L¹ rate for Wₙ](../results/DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_rate.md) · Invariance principles and Brownian motion
- [Theorem 17.3 · Almost sure Brownian limit of finite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · Invariance principles and Brownian motion
- [Theorem 17.32 · Brownian limit with vanishing mean of the maximal error over terminal times](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup.md) · Invariance principles and Brownian motion
- [Theorem 17.1 · Finite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.38 · Almost sure Brownian limit of finite-volume polymer laws for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · Invariance principles and Brownian motion
- [Theorem 17.2 · Infinite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.24 · Existence and uniqueness of the Brownian limit law](../results/DirectedPolymer.existsUnique_brownianMotionLaw_referenceWalkCovariance.md) · Invariance principles and Brownian motion
- [Definition 17.20 · Brownian motion with a prescribed covariance matrix](../results/DirectedPolymer.IsBrownianMotionLaw.md) · Invariance principles and Brownian motion
- [Theorem 16.1 · Existence of the infinite-volume polymer measure](../results/DirectedPolymer.exists_infiniteVolumePolymerMeasure.md) · Infinite-volume polymer measures

## Cite this result

[DP, Theorem 17.37] · `\cite[Theorem~17.37]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 17.37 in the bibliography](../bibliography.html?q=17.37)

- [Sergio Albeverio, Xian Yin Zhou · [CSY03] · Discussion after (1.8), p. 707, and bibliography, p. 722 (AZ96)](../bibliography.html#AZ96-sa)
- [Erwin Bolthausen · [CY06] · p. 1748, (1.3) and Theorem A, (1.4)–(1.5), and [5], p. 1769 (Bol89)](../bibliography.html#Bol89-sd)
- [Francis Comets, Quansheng Liu · §2.1, Proposition 2.1, (17)–(19), p. 317 (CL17)](../bibliography.html#CL17-sh)
- [Francis Comets, Tokuzo Shiga, Nobuo Yoshida · Discussion after (1.8), p. 707, and references on p. 722 (CSY03)](../bibliography.html#CSY03-sm)
- [Francis Comets, Nobuo Yoshida · Theorem A and § 5 (CY06)](../bibliography.html#r-as)
- [Monroe D. Donsker · [Ein09] · §1, Theorem (Donsker), pp. 5–6, and the uniform norm after (1.2), p. 6 (Don51)](../bibliography.html#Don51-sa)
- [U. Einmahl · §1, Theorem (Donsker), pp. 5–6, and the uniform norm after (1.2), p. 6 (Ein09)](../bibliography.html#Ein09-sa)
- [J. Z. Imbrie, T. Spencer · Theorem 1, (1.6), p. 610 (IS88)](../bibliography.html#IS88-sa)
- [Hubert Lacoin · Theorem 1.1, (1.3), §1.3, (1.5)–(1.6), p. 2, and Lemma 2.1, p. 4 (Lac25)](../bibliography.html#Lac25-sb)
- [Yakov G. Sinai · Theorem 4, p. 177, together with (1), p. 175 (Sin95)](../bibliography.html#Sin95-sd)
- [Renming Song, Xian Yin Zhou · Theorem 1, pp. 279–280, and Remark 2, p. 288 (SZ96)](../bibliography.html#SZ96-sb)

Comets and Yoshida attribute the earlier simple walk result to several authors. The original results differ in what they control.

Fix one admissible infinite-volume kernel before removing an exceptional null set. The walk may have drift and singular covariance.

**Historical account** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf#page=3)

Theorem A and (1.4), p. 1748

An almost sure functional limit in the simple walk second-moment region is recorded here. The authors cite several earlier contributions together. This broad account cannot assign each part to each paper.

**Earlier displacement result** · J. Z. Imbrie, T. Spencer · [Diffusion of directed polymers in a random environment](https://doi.org/10.1007/bf01019720) · [Journal of Statistical Physics 52(3-4) (1988), 609–626](https://doi.org/10.1007/bf01019720) · [Article text](https://uva.theopenscholar.com/files/john-imbrie/files/diffusiondirected.pdf#page=2)

Theorem 1, (1.6), p. 610

In dimension greater than two with small symmetric Bernoulli perturbations the mean square displacement is asymptotically diffusive almost surely. This alone does not give convergence of the path laws.

**Earlier displacement result** · Renming Song, Xian Yin Zhou · [A remark on diffusion of directed polymers in random environments](https://doi.org/10.1007/bf02175566) · [Journal of Statistical Physics 85(1-2) (1996), 277–289](https://doi.org/10.1007/bf02175566) · Published text

Theorem 1, pp. 279–280, and Remark 2, p. 288

Theorem 1 concerns squared displacement. Remark 2 mentions Wiener process behavior and refers to Albeverio and Zhou. It does not specify uniformity over later terminal times or a limit theorem for a fixed infinite-volume polymer law.

**Endpoint comparison** · Yakov G. Sinai · [A remark concerning random walks with random potentials](https://doi.org/10.4064/fm-147-2-173-180) · [Fundamenta Mathematicae 147(2) (1995), 173–180](https://doi.org/10.4064/fm-147-2-173-180) · [Article text](https://matwbn.icm.edu.pl/ksiazki/fm/fm147/fm14725.pdf#page=5)

Theorem 4, p. 177, together with (1), p. 175

The function depends on the endpoint displacement. This result alone does not compare laws on continuous paths.

**Historical lead** · Erwin Bolthausen · [A note on the diffusion of directed polymers in a random environment](https://doi.org/10.1007/bf01218584) · [Communications in Mathematical Physics 123(4) (1989), 529–534](https://doi.org/10.1007/bf01218584) · Indirect reference · original passage unverified

Through Francis Comets, Nobuo Yoshida · p. 1748, (1.3) and Theorem A, (1.4)–(1.5), and [5], p. 1769

Comets and Yoshida credit Bolthausen individually for the dichotomy. Theorem A groups four papers on the simple walk. That collective citation cannot establish individual priority for an infinite-volume law for general increments.

**Historical lead** · Sergio Albeverio, Xian Yin Zhou · [A martingale approach to directed polymers in a random environment](https://doi.org/10.1007/bf02213739) · [Journal of Theoretical Probability 9(1) (1996), 171–189](https://doi.org/10.1007/bf02213739) · Indirect reference · original passage unverified

Through Francis Comets, Tokuzo Shiga, Nobuo Yoshida · Discussion after (1.8), p. 707, and bibliography, p. 722

Comets, Shiga and Yoshida attribute an almost sure invariance principle to Albeverio and Zhou. Their description alone does not establish an infinite-volume law for general increments.

**Published path limit** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf#page=14)

Theorem 5.1, (5.3) and Remark 5.1, p. 1759

For the simple symmetric walk in dimension at least three, with positive β and all exponential moments, weak disorder gives convergence in probability over the environment for each fixed bounded continuous function under the infinite-volume polymer measure. Boundedness gives convergence in mean. The same numbering was checked in arXiv math/0411223v2, p. 13.

**Mode of convergence** · Hubert Lacoin · [A short proof of diffusivity for the directed polymers in the weak disorder phase](https://doi.org/10.1214/25-ecp693) · [Electronic Communications in Probability 30 (2025), paper 42, 1–6](https://doi.org/10.1214/25-ecp693) · Published text · [arXiv 2410.07068v2](https://arxiv.org/pdf/2410.07068v2)

Published version · Theorem 1.1, (1.3), §1.3, (1.5)–(1.6), p. 2, and Lemma 2.1, p. 4 · arXiv 2410.07068v2 · Theorem 1.1 and §1.3, p. 2, and Lemma 2.1, p. 3 · Both versions give the almost sure conclusion along a subsequence.

Lacoin obtains convergence in probability and then almost sure convergence along a subsequence. The full-sequence assertions here require an additional rate or summability argument. The transfer method alone gives no such rate.

**Rate comparison** · Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2)

Published version · §2.1, Proposition 2.1, (17)–(19), p. 317 · arXiv 1605.05108v2 · Proposition 2.1, (18)–(19), p. 6 · The stronger hypothesis of Proposition 2.1 appears in both editions.

The squared error estimate is for simple symmetric walk under a stronger restriction. This comparison concerns the partition function. The maximal estimates and the path limits use separate arguments.

**Reference walk** · U. Einmahl · [A new strong invariance principle for sums of independent random vectors](https://www.mathnet.ru/eng/znsl3149) · [Zap. Nauchn. Sem. POMI 364 (2009), 5–31. Translation in Journal of Mathematical Sciences 163(4) (2010), 311–327](https://www.mathnet.ru/eng/znsl3149) · Published text

§1, Theorem (Donsker), pp. 5–6, and the uniform norm after (1.2), p. 6

Einmahl states convergence of linearly interpolated sums of centered independent identically distributed vectors with finite second moment, using the uniform norm. For singular covariance one can apply the theorem on its range and include that subspace in the original space. Zero covariance gives the zero path.

**Historical lead** · Monroe D. Donsker · [An invariance principle for certain probability limit theorems](https://digitalcommons.rockefeller.edu/pamphlets-offprints-and-reprints/77/) · [Four Papers on Probability, Memoirs of the American Mathematical Society 6 (1951)](https://digitalcommons.rockefeller.edu/pamphlets-offprints-and-reprints/77/) · Indirect reference · original passage unverified

Through U. Einmahl · §1, Theorem (Donsker), pp. 5–6, and the uniform norm after (1.2), p. 6

The attribution through Einmahl concerns only the reference walk. Fix an infinite-volume kernel with the prescribed prefixes. Under the strict second-moment condition, one event of probability one works for all bounded continuous functions.

**Historical account** · Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · Published text · [author manuscript dated 24 July 2002](https://www.math.nagoya-u.ac.jp/~noby/pdf/csy.pdf)

Published version · Discussion after (1.8), p. 707, and references on p. 722 · author manuscript dated 24 July 2002 · Discussion after (1.8), p. 3 · The cited discussion is on p. 707 in the journal and p. 3 in the author manuscript.

The authors distinguish Imbrie and Spencer and Bolthausen on mean square displacement from Albeverio and Zhou on the almost sure invariance principle.

**Source status** · The earlier results marked indirect are described through the cited accounts.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Comets and Yoshida · Lacoin · Comets and Liu**. Diffusivity, maximal estimates and rates. Comets and Yoshida, Theorem A, p. 1748, and Theorem 5.1, p. 1759 · Lacoin, Lemma 2.1, p. 4 · Comets and Liu, Proposition 2.1, p. 317. Comparison from the recorded source review. Comets and Yoshida give a collective historical account of the almost sure limit under the strict second-moment condition in Theorem A. Their Theorem 5.1 gives convergence in probability for each fixed bounded continuous function under weak disorder. The almost sure arguments here need additional estimates or summability.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

- Hubert Lacoin · [A short proof of diffusivity for the directed polymers in the weak disorder phase](https://doi.org/10.1214/25-ecp693) · [Electronic Communications in Probability 30 (2025), paper 42, 1–6](https://doi.org/10.1214/25-ecp693) · [arXiv 2410.07068v2](https://arxiv.org/pdf/2410.07068v2) · [Passage](https://doi.org/10.1214/25-ecp693)

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

## Proof idea

Under the strict second-moment condition, Cauchy–Schwarz converts the mean-square estimate into the required power bound on mean absolute error. Apply the almost sure result for an infinite-volume law with the prescribed prefix probabilities.

## Lean implementation

The reference walk argument adapts scalar tightness and block estimates from ATLAS (Meta Platforms, Inc. and affiliates, with AutoformBot credit). The proof of positive association used for the polymer transfer credits Ahmed Bou-Rabee and the formal-math contributors, via Lattice-Probability and Critical2DKPZ. The argument using a countable family of functions also adapts Mathlib’s Portmanteau proofs by Kalle Kytölä. Four adaptations retain a separate notice. The polymer transfer is local.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/paths-limit.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.json)
