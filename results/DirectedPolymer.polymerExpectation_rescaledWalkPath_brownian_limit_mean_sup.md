# Theorem 17.32 · Brownian limit with vanishing mean of the maximal error over terminal times

[Numbered index](../numbers.html#n17.32) · [DP, Theorem 17.32]

Reader’s guide · Invariance principles and Brownian motion · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup
```

[Dependency map](../maps/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup.html) · [Text](../maps/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup.md) · [Data](../maps/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup.json)

## Mathematical statement

**Assumptions**

Assume weak disorder at the given site and admissible β in an independent, identically distributed environment. Each coordinate of one step has finite second moment. No invertibility of its covariance matrix is required.

Fix a bounded continuous function on path space. Assume weak disorder and finite coordinate second moments. Compare the expectation of the function under the rescaled polymer law with its expectation under Brownian motion whose covariance per unit time is the covariance of one increment. The mean over disorder of the supremum of the absolute difference tends to zero as n increases. Take the supremum over terminal times N ≥ n.

## Comparison with the literature

**Uniformity over terminal times · Stronger than Theorem 17.1**

Under weak disorder with finite coordinate second moments, take the supremum over later horizons before averaging over disorder. This strengthens the uniform convergence in mean in Theorem 17.1.

[Lacoin (2025) · Proposition 1.2, equation (1.7)](https://doi.org/10.1214/25-ecp693)

For events determined by later increments, Lacoin takes the supremum after averaging the error conditional on survival. The Brownian approximation here concerns a fixed bounded continuous function of the rescaled path. In each environment take the supremum of the absolute error over all terminal times at least as large as the observation time. The expectation of this supremum tends to zero. It bounds the supremum of the expectations in Theorem 17.1. The comparison with Lacoin involves a different class of functions. Almost sure convergence needs a separate argument.

**Outstanding reference question**

- Check earlier work on uniformity over terminal times and the original formulation of Donsker’s theorem.

[Compare by topic](../comparisons.html#n17.32)

## Setting and notation

- Observe the first n steps. Subtract the mean displacement, interpolate linearly and divide by √n. The topology on continuous paths on [0,1] is uniform convergence.
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- The statements concern each fixed bounded continuous function. This theorem gives no almost sure conclusion on a common event for all such functions.
- Take the supremum over terminal times separately in each environment. Its expectation bounds the supremum of the expectations.
- Taking the supremum over horizons inside the probability or expectation is the extra maximal estimate in this formulation.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.AlmostSureInvariance.A3

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.AlmostSureInvariance
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (h₂ : ∀ i : Fin d.val, MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure)
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x),
  let w := fun η j => (normalizedGibbsFactor ν β hExp (fun l => ω l η) j).val
  let c := fun i : Fin d.val => ∫ z : LatticeSite d, (z i : ℝ) ∂p.toMeasure
  ∀ (μ : ProbabilityMeasure C(Set.Icc (0 : ℝ) 1, Fin d.val → ℝ))
    (hμ : IsBrownianMotionLaw (referenceWalkCovariance p h₂) μ)
    (f : (C(Set.Icc (0 : ℝ) 1, Fin (d : ℕ) → ℝ)) →ᵇ ℝ),
    let Y := fun n N η => polymerExpectation p (w η) x N (fun b => f (rescaledWalkPath c (fun j => Real.sqrt j) n b))
    let error := fun n η => ⨆ k : ℕ, ENNReal.ofReal
      |Y n (n + k) η - (∫ y, f y ∂(μ : Measure _))|
    (∀ n : ℕ, AEMeasurable (error n) P) ∧
    Tendsto (fun n => ∫⁻ η, error n η ∂P) atTop (𝓝 0)
)
```

## Related results

- [Theorem 17.34 · Almost sure Brownian limit of finite-volume polymer laws under a polynomial L¹ rate for Wₙ](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_rate.md) · Invariance principles and Brownian motion
- [Theorem 17.35 · Almost sure Brownian limit of infinite-volume polymer laws under a polynomial L¹ rate for Wₙ](../results/DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_rate.md) · Invariance principles and Brownian motion
- [Theorem 17.3 · Almost sure Brownian limit of finite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · Invariance principles and Brownian motion
- [Theorem 17.37 · Almost sure Brownian limit of infinite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · Invariance principles and Brownian motion
- [Theorem 17.1 · Finite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.31 · Vanishing expected supremum of the error in polymer expectations under weak disorder for bounded functions asymptotically insensitive in mean to initial increments](../results/DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_mean_sup.md) · Invariance principles and Brownian motion
- [Theorem 17.33 · Almost sure decay of the error in polymer expectations under summability assumptions](../results/DirectedPolymer.ae_polymerExpectation_sub_referenceWalk_of_summable.md) · Invariance principles and Brownian motion
- [Theorem 17.2 · Infinite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Definition 17.20 · Brownian motion with a prescribed covariance matrix](../results/DirectedPolymer.IsBrownianMotionLaw.md) · Invariance principles and Brownian motion
- [Theorem 17.24 · Existence and uniqueness of the Brownian limit law](../results/DirectedPolymer.existsUnique_brownianMotionLaw_referenceWalkCovariance.md) · Invariance principles and Brownian motion

## Cite this result

[DP, Theorem 17.32] · `\cite[Theorem~17.32]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

### Citing the comparison

Under weak disorder and finite coordinate second moments we use the Brownian approximation with the supremum over later horizons inside the expectation [DP, Theorem 17.32]. For suprema over future events and terminal times after conditional averaging, see Lacoin (2025, Proposition 1.2, equation (1.7)).

~~~tex
Under weak disorder and finite coordinate second moments we use the Brownian approximation with the supremum over later horizons inside the expectation~\cite[Theorem~17.32]{DirectedPolymer010}. For suprema over future events and terminal times after conditional averaging, see Lacoin~\cite[Proposition 1.2, equation (1.7)]{Lacoin2025}.
~~~

[Paper and library BibTeX](../citations/theorem-17.32.bib)

## Mathematical sources

[Find Theorem 17.32 in the bibliography](../bibliography.html?q=17.32)

- [Francis Comets, Nobuo Yoshida · § 5 · (5.1)–(5.3) (CY06)](../bibliography.html#r-scale)
- [Monroe D. Donsker · [Ein09] · §1, Theorem (Donsker), pp. 5–6, and the uniform norm after (1.2), p. 6 (Don51)](../bibliography.html#Don51-sa)
- [U. Einmahl · §1, Theorem (Donsker), pp. 5–6, and the uniform norm after (1.2), p. 6 (Ein09)](../bibliography.html#Ein09-sa)
- [Hubert Lacoin · Proposition 1.2, equations (1.7)–(1.8) (Lac25)](../bibliography.html#Lac25-r2)

Comets and Yoshida treat the diagonal limit. Lacoin gives a shorter transfer argument.

First take the supremum of errors for each environment, then the mean. This controls the supremum of the means. No rate assumption or strict second-moment condition is required.

**Published path limit** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf#page=14)

Theorem 5.1, (5.2) and Remark 5.1, p. 1759

For the simple symmetric walk in dimension at least three, with positive β and all exponential moments, weak disorder gives convergence in probability over the environment for each fixed bounded continuous function when the observed length is also the terminal time. Boundedness gives convergence in mean. The same numbering was checked in arXiv math/0411223v2, p. 13.

**Maximal estimate comparison** · Hubert Lacoin · [A short proof of diffusivity for the directed polymers in the weak disorder phase](https://doi.org/10.1214/25-ecp693) · [Electronic Communications in Probability 30 (2025), paper 42, 1–6](https://doi.org/10.1214/25-ecp693) · Published text · [arXiv 2410.07068v2](https://arxiv.org/pdf/2410.07068v2)

Published version · Proposition A, p. 2, Proposition 1.2, (1.7)–(1.8), p. 3, and Lemma 2.1, (2.1), p. 4 · arXiv 2410.07068v2 · Proposition 1.2, (2), p. 2, and Lemma 2.1, (3), p. 3 · The comparison is (1.7) in the journal and (2) in the preprint. The mean is taken before maximizing.

Let W∞ be the limit of the normalized partition function. Lacoin assumes that the event W∞ > 0 has positive probability and conditions on it. By Proposition A this event agrees almost surely with survival. For an event determined by increments after step m, compare its probability under the polymer law and under the reference walk. In (1.7) the conditional mean of the absolute difference tends to zero as m tends to infinity, uniformly over such events and terminal times. Both suprema are outside the expectation. In (1.8) one first averages the polymer probability and then takes the absolute difference from the reference walk probability. Theorem 17.32 fixes a bounded continuous function of the rescaled path and takes the supremum over later terminal times before averaging over disorder. The function classes differ, so the order of averaging alone does not imply a comparison.

**Reference walk** · U. Einmahl · [A new strong invariance principle for sums of independent random vectors](https://www.mathnet.ru/eng/znsl3149) · [Zap. Nauchn. Sem. POMI 364 (2009), 5–31. Translation in Journal of Mathematical Sciences 163(4) (2010), 311–327](https://www.mathnet.ru/eng/znsl3149) · Published text

§1, Theorem (Donsker), pp. 5–6, and the uniform norm after (1.2), p. 6

Einmahl states convergence of linearly interpolated sums of centered independent identically distributed vectors with finite second moment, using the uniform norm. For singular covariance one can apply the theorem on its range and include that subspace in the original space. Zero covariance gives the zero path.

**Historical lead** · Monroe D. Donsker · [An invariance principle for certain probability limit theorems](https://digitalcommons.rockefeller.edu/pamphlets-offprints-and-reprints/77/) · [Four Papers on Probability, Memoirs of the American Mathematical Society 6 (1951)](https://digitalcommons.rockefeller.edu/pamphlets-offprints-and-reprints/77/) · Indirect reference · original passage unverified

Through U. Einmahl · §1, Theorem (Donsker), pp. 5–6, and the uniform norm after (1.2), p. 6

The attribution through Einmahl concerns only the reference walk. Here the supremum over terminal times N ≥ n is taken before the mean over disorder. This stronger control requires a separate polymer estimate.

**Source status** · The earlier results marked indirect are described through the cited accounts.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Comets and Yoshida · Lacoin · Comets and Liu**. Diffusivity, maximal estimates and rates. Comets and Yoshida, Theorem A, p. 1748, and Theorem 5.1, p. 1759 · Lacoin, Lemma 2.1, p. 4 · Comets and Liu, Proposition 2.1, p. 317. Comparison from the recorded source review. Comets and Yoshida give a collective historical account of the almost sure limit under the strict second-moment condition in Theorem A. Their Theorem 5.1 gives convergence in probability for each fixed bounded continuous function under weak disorder. The almost sure arguments here need additional estimates or summability.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

- Hubert Lacoin · [A short proof of diffusivity for the directed polymers in the weak disorder phase](https://doi.org/10.1214/25-ecp693) · [Electronic Communications in Probability 30 (2025), paper 42, 1–6](https://doi.org/10.1214/25-ecp693) · [arXiv 2410.07068v2](https://arxiv.org/pdf/2410.07068v2) · [Passage](https://doi.org/10.1214/25-ecp693)

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

## Proof idea

Replacing finitely many initial increments changes the rescaled path by a distance tending to zero in probability under the reference law. Convergence in law of the walk and bounded continuity give a vanishing mean replacement error. The comparison with the walk now controls the expectation of the supremum over terminal times. Restrict to terminal times at least as large as the observation length and add the deterministic error in the Brownian limit.

## Lean implementation

The reference walk argument adapts scalar tightness and block estimates from ATLAS (Meta Platforms, Inc. and affiliates, with AutoformBot credit). The proof of positive association used for the polymer transfer credits Ahmed Bou-Rabee and the formal-math contributors, via Lattice-Probability and Critical2DKPZ. Four adaptations retain a separate notice. The polymer transfer is local.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/paths-limit.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup.json)
