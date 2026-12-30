# Theorem 17.27 · Donsker’s theorem for simple symmetric walk

[Numbered index](../numbers.html#n17.27) · [DP, Theorem 17.27]

Reader’s guide · Invariance principles and Brownian motion · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.simpleSymmetric_rescaledWalkPath_tendstoInDistribution
```

[Dependency map](../maps/DirectedPolymer.simpleSymmetric_rescaledWalkPath_tendstoInDistribution.html) · [Text](../maps/DirectedPolymer.simpleSymmetric_rescaledWalkPath_tendstoInDistribution.md) · [Data](../maps/DirectedPolymer.simpleSymmetric_rescaledWalkPath_tendstoInDistribution.json)

## Mathematical statement

**Assumptions**

Use the stated covariance matrix for the definition of a Brownian law. For the invariance principle use a lattice step law with finite second moments in every coordinate.

For simple symmetric walk in fixed positive dimension d, no centering is needed. There is a unique Brownian law with covariance rate equal to the identity divided by d, and the interpolated paths divided by √n converge in distribution to this law in the uniform topology.

## Comparison with the literature

**Specialization**

Simple symmetric walk has zero drift and covariance equal to the identity divided by the dimension. These values select the corresponding Brownian law.

**Outstanding reference question**

- Check the 1951 theorem for dimension, normalization, path construction, mode of convergence and permitted functions.

[Compare by topic](../comparisons.html#n17.27)

## Setting and notation

- Observe the first n steps. Subtract the mean displacement, interpolate linearly and divide by √n. The topology on continuous paths on [0,1] is uniform convergence.

## Scope

- The reference walk is viewed under its own probability law. The simple symmetric specialization uses covariance equal to the identity divided by the dimension.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.Donsker.B4

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Donsker
import DirectedPolymer.AlmostSureInvariance
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem simpleSymmetric_rescaledWalkPath_tendstoInDistribution : (
∀ d : ℕ+,
  let p := simpleSymmetricStepDistribution d
  let covMatrix := ((d.val : ℝ)⁻¹ • (1 : Matrix (Fin d.val) (Fin d.val) ℝ))
  letI : IsProbabilityMeasure (referenceWalkIncrementLaw p) := by
    unfold referenceWalkIncrementLaw
    infer_instance
  ∃ μ : ProbabilityMeasure C(Set.Icc (0 : ℝ) 1, Fin d.val → ℝ),
    IsBrownianMotionLaw covMatrix μ ∧
    (∀ ρ, IsBrownianMotionLaw covMatrix ρ → ρ = μ) ∧
    TendstoInDistribution (rescaledWalkPath 0 (fun j => Real.sqrt j))
      atTop id (fun _ => referenceWalkIncrementLaw p) (μ : Measure _)
)
```

## Related results

- [Theorem 17.28 · Brownian limit of finite-volume polymer laws for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_polymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.29 · Brownian limit of infinite-volume polymer laws for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.38 · Almost sure Brownian limit of finite-volume polymer laws for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · Invariance principles and Brownian motion
- [Theorem 17.39 · Almost sure Brownian limit of infinite-volume polymer laws for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · Invariance principles and Brownian motion
- [Theorem 17.26 · Covariance for simple symmetric walk](../results/DirectedPolymer.simpleSymmetricStepDistribution_referenceWalkCovariance.md) · Invariance principles and Brownian motion
- [Definition 1.15 · Simple symmetric increment law](../results/DirectedPolymer.simpleSymmetricStepDistribution.md) · Paths and partition functions
- [Theorem 17.1 · Finite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.2 · Infinite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion

## Cite this result

[DP, Theorem 17.27] · `\cite[Theorem~17.27]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 17.27 in the bibliography](../bibliography.html?q=17.27)

- [Monroe D. Donsker · Donsker’s theorem as stated by Einmahl (Don51)](../bibliography.html#Don51-r1)
- [U. Einmahl · Theorem (Donsker), Section 1 (Ein09)](../bibliography.html#Ein09-r1)

Specialize the vector theorem to the simple symmetric walk using its covariance. The historical reference is identified through Einmahl.

**Comparison** · U. Einmahl · [A new strong invariance principle for sums of independent random vectors](https://www.mathnet.ru/eng/znsl3149) · [Zap. Nauchn. Sem. POMI 364 (2009), 5–31. Translation in Journal of Mathematical Sciences 163(4) (2010), 311–327](https://www.mathnet.ru/eng/znsl3149) · Published text

§1, Theorem (Donsker), pp. 5–6, and the uniform norm after (1.2), p. 6

Einmahl states convergence of linearly interpolated sums of centered independent identically distributed vectors with finite second moment, using the uniform norm. For singular covariance one can apply the theorem on its range and include that subspace in the original space. Zero covariance gives the zero path.

**Historical lead** · Monroe D. Donsker · [An invariance principle for certain probability limit theorems](https://digitalcommons.rockefeller.edu/pamphlets-offprints-and-reprints/77/) · [Four Papers on Probability, Memoirs of the American Mathematical Society 6 (1951)](https://digitalcommons.rockefeller.edu/pamphlets-offprints-and-reprints/77/) · Indirect reference · original passage unverified

Through U. Einmahl · §1, Theorem (Donsker), pp. 5–6, and the uniform norm after (1.2), p. 6

Einmahl names Donsker for the vector invariance principle. The reference walk theorem applies directly after computing the mean zero and covariance equal to the identity divided by d. The library also states uniqueness of the limiting law.

**Source status** · The earlier results marked indirect are described through the cited accounts.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Einmahl · Comets and Yoshida · Lacoin**. Donsker’s theorem and polymer diffusivity. Einmahl, §1, pp. 5–6 · Comets and Yoshida, Theorem 5.1, (5.2)–(5.3) and Remark 5.1, p. 1759 · Lacoin, Theorem 1.1, p. 2. Comparison from the recorded source review. Einmahl describes the reference walk limit. The polymer result of Comets and Yoshida concerns simple random walk in dimension at least three under weak disorder. For a fixed bounded continuous function, it gives convergence in probability over the environment, both at terminal time n and in infinite volume.

- U. Einmahl · [A new strong invariance principle for sums of independent random vectors](https://www.mathnet.ru/eng/znsl3149) · [Zap. Nauchn. Sem. POMI 364 (2009), 5–31. Translation in Journal of Mathematical Sciences 163(4) (2010), 311–327](https://www.mathnet.ru/eng/znsl3149) · [Passage](https://www.mathnet.ru/eng/znsl3149)

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

- Hubert Lacoin · [A short proof of diffusivity for the directed polymers in the weak disorder phase](https://doi.org/10.1214/25-ecp693) · [Electronic Communications in Probability 30 (2025), paper 42, 1–6](https://doi.org/10.1214/25-ecp693) · [arXiv 2410.07068v2](https://arxiv.org/pdf/2410.07068v2) · [Passage](https://doi.org/10.1214/25-ecp693)

## Proof idea

Insert the zero mean and the computed covariance of a simple symmetric step into the existence, uniqueness and convergence results for the reference walk. Bounded increments supply the required coordinate moments.

## Lean implementation

The reference walk proof adapts scalar tightness and block arguments from ATLAS by Meta Platforms, Inc. and affiliates, with AutoformBot credit. Four adaptations retain a separate notice. The polymer transfer is local.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/paths-limit.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.simpleSymmetric_rescaledWalkPath_tendstoInDistribution.json)
