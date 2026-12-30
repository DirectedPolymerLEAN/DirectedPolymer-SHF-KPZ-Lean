# Theorem 17.28 · Brownian limit of finite-volume polymer laws for simple symmetric walk

[Numbered index](../numbers.html#n17.28) · [DP, Theorem 17.28]

Reader’s guide · Invariance principles and Brownian motion · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.simpleSymmetric_polymerExpectation_rescaledWalkPath_brownian_limit
```

[Dependency map](../maps/DirectedPolymer.simpleSymmetric_polymerExpectation_rescaledWalkPath_brownian_limit.html) · [Text](../maps/DirectedPolymer.simpleSymmetric_polymerExpectation_rescaledWalkPath_brownian_limit.md) · [Data](../maps/DirectedPolymer.simpleSymmetric_polymerExpectation_rescaledWalkPath_brownian_limit.json)

## Mathematical statement

**Assumptions**

Assume weak disorder at the given site and admissible β in an independent, identically distributed environment. Use simple symmetric increments in fixed positive dimension.

For simple symmetric walk in fixed dimension d under weak disorder, the limiting Brownian motion has covariance per unit time equal to the identity matrix divided by d. For each fixed bounded continuous function on path space, the mean absolute error tends to zero uniformly over deterministic N ≥ n. Convergence in probability also holds for N = n.

## Comparison with the literature

**Specialization · Uniformity**

In weak disorder the mean absolute error tends to zero uniformly over later deterministic horizons for simple symmetric walk. Its Brownian covariance per unit time is the identity divided by the dimension.

**Outstanding reference question**

- Check the original theorem of Donsker. The vector version in Einmahl and the published comparison with Lacoin have been checked.

[Compare by topic](../comparisons.html#n17.28)

## Setting and notation

- Observe the first n steps. Subtract the mean displacement, interpolate linearly and divide by √n. The topology on continuous paths on [0,1] is uniform convergence.
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- The statements concern each fixed bounded continuous function. This theorem gives no almost sure conclusion on a common event for all such functions.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.Donsker.C3

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Donsker
import DirectedPolymer.AlmostSureInvariance
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem simpleSymmetric_polymerExpectation_rescaledWalkPath_brownian_limit : (
∀ {d : ℕ+}
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder (simpleSymmetricStepDistribution d) ν β hExp P ω x),
  let p := simpleSymmetricStepDistribution d
  let w := fun η j => (normalizedGibbsFactor ν β hExp (fun l => ω l η) j).val
  ∀ (μ : ProbabilityMeasure C(Set.Icc (0 : ℝ) 1, Fin d.val → ℝ))
    (hμ : IsBrownianMotionLaw ((d.val : ℝ)⁻¹ • (1 : Matrix (Fin d.val) (Fin d.val) ℝ)) μ)
    (f : (C(Set.Icc (0 : ℝ) 1, Fin (d : ℕ) → ℝ)) →ᵇ ℝ),
    let Y := fun n N η => polymerExpectation p (w η) x N (fun b => f (rescaledWalkPath 0 (fun j => Real.sqrt j) n b))
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n ≤ N →
      Integrable (Y n N) P ∧ (∫ η, |Y n N η - (∫ y, f y ∂(μ : Measure _))| ∂P) < ε) ∧
    TendstoInMeasure P (fun n => Y n n) atTop (fun _ => ∫ y, f y ∂(μ : Measure _))
)
```

## Related results

- [Theorem 17.29 · Brownian limit of infinite-volume polymer laws for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.38 · Almost sure Brownian limit of finite-volume polymer laws for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · Invariance principles and Brownian motion
- [Theorem 17.39 · Almost sure Brownian limit of infinite-volume polymer laws for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · Invariance principles and Brownian motion
- [Theorem 17.27 · Donsker’s theorem for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_rescaledWalkPath_tendstoInDistribution.md) · Invariance principles and Brownian motion
- [Theorem 17.2 · Infinite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.1 · Finite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.3 · Almost sure Brownian limit of finite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · Invariance principles and Brownian motion
- [Definition 17.20 · Brownian motion with a prescribed covariance matrix](../results/DirectedPolymer.IsBrownianMotionLaw.md) · Invariance principles and Brownian motion
- [Theorem 17.24 · Existence and uniqueness of the Brownian limit law](../results/DirectedPolymer.existsUnique_brownianMotionLaw_referenceWalkCovariance.md) · Invariance principles and Brownian motion
- [Theorem 17.26 · Covariance for simple symmetric walk](../results/DirectedPolymer.simpleSymmetricStepDistribution_referenceWalkCovariance.md) · Invariance principles and Brownian motion

## Cite this result

[DP, Theorem 17.28] · `\cite[Theorem~17.28]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 17.28 in the bibliography](../bibliography.html?q=17.28)

- [Francis Comets, Nobuo Yoshida · Theorem 1.2 (CY06)](../bibliography.html#thm-1-2)
- [Francis Comets, Nobuo Yoshida · Theorem 5.1 (CY06)](../bibliography.html#thm-5-1)
- [Monroe D. Donsker · [Ein09] · §1, Theorem (Donsker), pp. 5–6, and the uniform norm after (1.2), p. 6 (Don51)](../bibliography.html#Don51-sa)
- [U. Einmahl · §1, Theorem (Donsker), pp. 5–6, and the uniform norm after (1.2), p. 6 (Ein09)](../bibliography.html#Ein09-sa)
- [Hubert Lacoin · Theorem 1.1, equation (1.3) (Lac25)](../bibliography.html#Lac25-r1)

Comets and Yoshida give the weak-disorder polymer limit. Donsker’s theorem concerns the underlying walk.

Here n steps are observed while the deterministic terminal time N may be any integer at least n. The supremum is taken after averaging each error over the environment. The simple symmetric specialization has zero drift and covariance I/d.

**Published path limit** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf#page=14)

Theorem 5.1, (5.2) and Remark 5.1, p. 1759

For the simple symmetric walk in dimension at least three, with positive β and all exponential moments, weak disorder gives convergence in probability over the environment for each fixed bounded continuous function when the observed length is also the terminal time. Boundedness gives convergence in mean. The same numbering was checked in arXiv math/0411223v2, p. 13.

**Finite path limit** · Hubert Lacoin · [A short proof of diffusivity for the directed polymers in the weak disorder phase](https://doi.org/10.1214/25-ecp693) · [Electronic Communications in Probability 30 (2025), paper 42, 1–6](https://doi.org/10.1214/25-ecp693) · Published text · [arXiv 2410.07068v2](https://arxiv.org/pdf/2410.07068v2)

Published version · Proposition A, p. 2, and Theorem 1.1, (1.3), p. 2, and Lemma 2.1, (2.1), with §2.2, p. 4 · arXiv 2410.07068v2 · Theorem 1.1, (1), p. 2, and Lemma 2.1, (3), p. 3 · The journal numbers equations by section. The path topology is unchanged.

Let W∞ be the limit of the normalized partition function. Lacoin assumes that the event W∞ > 0 has positive probability and conditions on it. By Proposition A this event agrees almost surely with survival. For simple symmetric walk with independent, identically distributed nonnegative weights of mean one, fix a bounded continuous function on the space of continuous paths on [0, 1] with the uniform norm. As the duration grows, its expectation under the diffusively rescaled polymer law converges in probability to its Brownian expectation. The covariance per unit time is the identity matrix divided by the dimension. Theorem 1.1 takes the observation time equal to the terminal time. Uniformity over all later terminal times takes a further argument. In the coupling after (2.8), twice the number of replaced steps bounds the displacement.

**Reference walk** · U. Einmahl · [A new strong invariance principle for sums of independent random vectors](https://www.mathnet.ru/eng/znsl3149) · [Zap. Nauchn. Sem. POMI 364 (2009), 5–31. Translation in Journal of Mathematical Sciences 163(4) (2010), 311–327](https://www.mathnet.ru/eng/znsl3149) · Published text

§1, Theorem (Donsker), pp. 5–6, and the uniform norm after (1.2), p. 6

Einmahl states convergence of linearly interpolated sums of centered independent identically distributed vectors with finite second moment, using the uniform norm. For singular covariance one can apply the theorem on its range and include that subspace in the original space. Zero covariance gives the zero path.

**Historical lead** · Monroe D. Donsker · [An invariance principle for certain probability limit theorems](https://digitalcommons.rockefeller.edu/pamphlets-offprints-and-reprints/77/) · [Four Papers on Probability, Memoirs of the American Mathematical Society 6 (1951)](https://digitalcommons.rockefeller.edu/pamphlets-offprints-and-reprints/77/) · Indirect reference · original passage unverified

Through U. Einmahl · §1, Theorem (Donsker), pp. 5–6, and the uniform norm after (1.2), p. 6

The attribution through Einmahl concerns only the reference walk. For simple symmetric steps the covariance is the identity divided by d. Uniformity of mean absolute errors over N ≥ n requires a polymer argument.

**Source status** · The earlier results marked indirect are described through the cited accounts.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Einmahl · Comets and Yoshida · Lacoin**. Donsker’s theorem and polymer diffusivity. Einmahl, §1, pp. 5–6 · Comets and Yoshida, Theorem 5.1, (5.2)–(5.3) and Remark 5.1, p. 1759 · Lacoin, Theorem 1.1, p. 2. Comparison from the recorded source review. Einmahl describes the reference walk limit. The polymer result of Comets and Yoshida concerns simple random walk in dimension at least three under weak disorder. For a fixed bounded continuous function, it gives convergence in probability over the environment, both at terminal time n and in infinite volume.

- U. Einmahl · [A new strong invariance principle for sums of independent random vectors](https://www.mathnet.ru/eng/znsl3149) · [Zap. Nauchn. Sem. POMI 364 (2009), 5–31. Translation in Journal of Mathematical Sciences 163(4) (2010), 311–327](https://www.mathnet.ru/eng/znsl3149) · [Passage](https://www.mathnet.ru/eng/znsl3149)

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

- Hubert Lacoin · [A short proof of diffusivity for the directed polymers in the weak disorder phase](https://doi.org/10.1214/25-ecp693) · [Electronic Communications in Probability 30 (2025), paper 42, 1–6](https://doi.org/10.1214/25-ecp693) · [arXiv 2410.07068v2](https://arxiv.org/pdf/2410.07068v2) · [Passage](https://doi.org/10.1214/25-ecp693)

## Proof idea

Symmetry gives zero drift and the coordinate calculation gives the covariance of a simple symmetric step. Apply the finite-volume weak-disorder comparison to the rescaled walk with this Brownian limit. The bound on mean absolute error also gives convergence in probability on the diagonal.

## Lean implementation

The reference walk argument adapts scalar tightness and block estimates from ATLAS (Meta Platforms, Inc. and affiliates, with AutoformBot credit). The proof of positive association used for the polymer transfer credits Ahmed Bou-Rabee and the formal-math contributors, via Lattice-Probability and Critical2DKPZ. Four adaptations retain a separate notice. The polymer transfer is local.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/paths-limit.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.simpleSymmetric_polymerExpectation_rescaledWalkPath_brownian_limit.json)
