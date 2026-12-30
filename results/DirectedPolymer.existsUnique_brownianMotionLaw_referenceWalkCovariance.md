# Theorem 17.24 · Existence and uniqueness of the Brownian limit law

[Numbered index](../numbers.html#n17.24) · [DP, Theorem 17.24]

Reader’s guide · Invariance principles and Brownian motion · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.existsUnique_brownianMotionLaw_referenceWalkCovariance
```

[Dependency map](../maps/DirectedPolymer.existsUnique_brownianMotionLaw_referenceWalkCovariance.html) · [Text](../maps/DirectedPolymer.existsUnique_brownianMotionLaw_referenceWalkCovariance.md) · [Data](../maps/DirectedPolymer.existsUnique_brownianMotionLaw_referenceWalkCovariance.json)

## Mathematical statement

**Assumptions**

Use the stated covariance matrix for the definition of a Brownian law. For the invariance principle use a lattice step law with finite second moments in every coordinate.

For every step law with finite second moments in each coordinate there exists exactly one Brownian law on continuous paths starting from zero with covariance per unit time equal to the covariance of one step. This includes a deterministic step, whose centered limit is the zero path.

## Comparison with the literature

**Corresponding formulation**

Einmahl supplies the vector invariance principle for comparison. The library separates the covariance, finite-dimensional convergence, tightness and identification of the limiting law.

**Outstanding reference question**

- Check the 1951 theorem for dimension, normalization, path construction, mode of convergence and permitted functions.

[Compare by topic](../comparisons.html#n17.24)

## Setting and notation

- Observe the first n steps. Subtract the mean displacement, interpolate linearly and divide by √n. The topology on continuous paths on [0,1] is uniform convergence.

## Scope

- The reference walk is viewed under its own probability law. The simple symmetric specialization uses covariance equal to the identity divided by the dimension.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.Donsker.B1

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Donsker
import DirectedPolymer.AlmostSureInvariance
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem existsUnique_brownianMotionLaw_referenceWalkCovariance : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (h₂ : ∀ i : Fin d.val, MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure),
  ∃! μ : ProbabilityMeasure C(Set.Icc (0 : ℝ) 1, Fin d.val → ℝ),
    IsBrownianMotionLaw (referenceWalkCovariance p h₂) μ
)
```

## Related results

- [Theorem 17.23 · Tightness of the rescaled walk on continuous paths](../results/DirectedPolymer.rescaledWalkPath_isTightMeasureSet.md) · Invariance principles and Brownian motion
- [Theorem 17.25 · Donsker’s theorem for the centered reference walk](../results/DirectedPolymer.rescaledWalkPath_tendstoInDistribution.md) · Invariance principles and Brownian motion
- [Theorem 17.1 · Finite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.2 · Infinite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.3 · Almost sure Brownian limit of finite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · Invariance principles and Brownian motion

## Cite this result

[DP, Theorem 17.24] · `\cite[Theorem~17.24]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 17.24 in the bibliography](../bibliography.html?q=17.24)

- [Monroe D. Donsker · [Ein09] · §1, Theorem (Donsker), pp. 5–6, and the uniform norm after (1.2), p. 6 (Don51)](../bibliography.html#Don51-sa)
- [U. Einmahl · §1, Theorem (Donsker), pp. 5–6, and the uniform norm after (1.2), p. 6 (Ein09)](../bibliography.html#Ein09-sa)

The limit is specified as a unique law, even when the covariance is singular. The historical reference is identified through Einmahl.

**Comparison** · U. Einmahl · [A new strong invariance principle for sums of independent random vectors](https://www.mathnet.ru/eng/znsl3149) · [Zap. Nauchn. Sem. POMI 364 (2009), 5–31. Translation in Journal of Mathematical Sciences 163(4) (2010), 311–327](https://www.mathnet.ru/eng/znsl3149) · Published text

§1, Theorem (Donsker), pp. 5–6, and the uniform norm after (1.2), p. 6

Einmahl states convergence of linearly interpolated sums of centered independent identically distributed vectors with finite second moment, using the uniform norm. For singular covariance one can apply the theorem on its range and include that subspace in the original space. Zero covariance gives the zero path.

**Historical lead** · Monroe D. Donsker · [An invariance principle for certain probability limit theorems](https://digitalcommons.rockefeller.edu/pamphlets-offprints-and-reprints/77/) · [Four Papers on Probability, Memoirs of the American Mathematical Society 6 (1951)](https://digitalcommons.rockefeller.edu/pamphlets-offprints-and-reprints/77/) · Indirect reference · original passage unverified

Through U. Einmahl · §1, Theorem (Donsker), pp. 5–6, and the uniform norm after (1.2), p. 6

Einmahl names Donsker for the vector invariance principle. The covariance determines the Gaussian increments. The library supplies existence and uniqueness of the law on continuous paths, including a constant path when the covariance vanishes.

**Source status** · The earlier results marked indirect are described through the cited accounts.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Einmahl · Comets and Yoshida · Lacoin**. Donsker’s theorem and polymer diffusivity. Einmahl, §1, pp. 5–6 · Comets and Yoshida, Theorem 5.1, (5.2)–(5.3) and Remark 5.1, p. 1759 · Lacoin, Theorem 1.1, p. 2. Comparison from the recorded source review. Einmahl describes the reference walk limit. The polymer result of Comets and Yoshida concerns simple random walk in dimension at least three under weak disorder. For a fixed bounded continuous function, it gives convergence in probability over the environment, both at terminal time n and in infinite volume.

- U. Einmahl · [A new strong invariance principle for sums of independent random vectors](https://www.mathnet.ru/eng/znsl3149) · [Zap. Nauchn. Sem. POMI 364 (2009), 5–31. Translation in Journal of Mathematical Sciences 163(4) (2010), 311–327](https://www.mathnet.ru/eng/znsl3149) · [Passage](https://www.mathnet.ru/eng/znsl3149)

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

- Hubert Lacoin · [A short proof of diffusivity for the directed polymers in the weak disorder phase](https://doi.org/10.1214/25-ecp693) · [Electronic Communications in Probability 30 (2025), paper 42, 1–6](https://doi.org/10.1214/25-ecp693) · [arXiv 2410.07068v2](https://arxiv.org/pdf/2410.07068v2) · [Passage](https://doi.org/10.1214/25-ecp693)

## Proof idea

Tightness gives a subsequential limit of the scaled reference walks. Identify its starting point and independent Gaussian increments by passing to the limit in the increment laws. The finite-dimensional distributions determine a law on continuous paths uniquely, even for singular covariance.

## Lean implementation

The reference walk proof adapts scalar tightness and block arguments from ATLAS by Meta Platforms, Inc. and affiliates, with AutoformBot credit. Four adaptations retain a separate notice. The polymer transfer is local.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/paths-limit.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.existsUnique_brownianMotionLaw_referenceWalkCovariance.json)
