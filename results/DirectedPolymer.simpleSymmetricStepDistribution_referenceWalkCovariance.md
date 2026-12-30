# Theorem 17.26 · Covariance for simple symmetric walk

[Numbered index](../numbers.html#n17.26) · [DP, Theorem 17.26]

Reader’s guide · Invariance principles and Brownian motion · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.simpleSymmetricStepDistribution_referenceWalkCovariance
```

[Dependency map](../maps/DirectedPolymer.simpleSymmetricStepDistribution_referenceWalkCovariance.html) · [Text](../maps/DirectedPolymer.simpleSymmetricStepDistribution_referenceWalkCovariance.md) · [Data](../maps/DirectedPolymer.simpleSymmetricStepDistribution_referenceWalkCovariance.json)

## Mathematical statement

**Assumptions**

Use the stated covariance matrix for the definition of a Brownian law. For the invariance principle use a lattice step law with finite second moments in every coordinate.

For simple symmetric walk in any positive dimension d the one-step covariance matrix is the identity divided by d. Distinct coordinates are uncorrelated, although only one coordinate moves at each step.

## Comparison with the literature

**Specialization**

Simple symmetric walk has zero drift and covariance equal to the identity divided by the dimension. These values select the corresponding Brownian law.

**Outstanding reference question**

- Check the 1951 theorem for dimension, normalization, path construction, mode of convergence and permitted functions.

[Compare by topic](../comparisons.html#n17.26)

## Setting and notation

- Observe the first n steps. Subtract the mean displacement, interpolate linearly and divide by √n. The topology on continuous paths on [0,1] is uniform convergence.

## Scope

- The reference walk is viewed under its own probability law. The simple symmetric specialization uses covariance equal to the identity divided by the dimension.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.Donsker.B3

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Donsker
import DirectedPolymer.AlmostSureInvariance
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem simpleSymmetricStepDistribution_referenceWalkCovariance : (
∀ d : ℕ+,
  referenceWalkCovariance (simpleSymmetricStepDistribution d)
    (simpleSymmetricStepDistribution_mean_and_second_moment d).2.1 =
    ((d.val : ℝ)⁻¹ • (1 : Matrix (Fin d.val) (Fin d.val) ℝ))
)
```

## Related results

- [Theorem 17.25 · Donsker’s theorem for the centered reference walk](../results/DirectedPolymer.rescaledWalkPath_tendstoInDistribution.md) · Invariance principles and Brownian motion
- [Theorem 17.27 · Donsker’s theorem for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_rescaledWalkPath_tendstoInDistribution.md) · Invariance principles and Brownian motion
- [Definition 1.15 · Simple symmetric increment law](../results/DirectedPolymer.simpleSymmetricStepDistribution.md) · Paths and partition functions
- [Theorem 17.1 · Finite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.2 · Infinite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.3 · Almost sure Brownian limit of finite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · Invariance principles and Brownian motion

## Cite this result

[DP, Theorem 17.26] · `\cite[Theorem~17.26]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 17.26 in the bibliography](../bibliography.html?q=17.26)

- [Monroe D. Donsker · [Ein09] · §1, Theorem (Donsker), pp. 5–6, and the uniform norm after (1.2), p. 6 (Don51)](../bibliography.html#Don51-sa)
- [U. Einmahl · §1, Theorem (Donsker), pp. 5–6, and the uniform norm after (1.2), p. 6 (Ein09)](../bibliography.html#Ein09-sa)

The covariance computation uses only the simple symmetric step law. The historical reference is identified through Einmahl.

**Comparison** · U. Einmahl · [A new strong invariance principle for sums of independent random vectors](https://www.mathnet.ru/eng/znsl3149) · [Zap. Nauchn. Sem. POMI 364 (2009), 5–31. Translation in Journal of Mathematical Sciences 163(4) (2010), 311–327](https://www.mathnet.ru/eng/znsl3149) · Published text

§1, Theorem (Donsker), pp. 5–6, and the uniform norm after (1.2), p. 6

Einmahl states convergence of linearly interpolated sums of centered independent identically distributed vectors with finite second moment, using the uniform norm. For singular covariance one can apply the theorem on its range and include that subspace in the original space. Zero covariance gives the zero path.

**Historical lead** · Monroe D. Donsker · [An invariance principle for certain probability limit theorems](https://digitalcommons.rockefeller.edu/pamphlets-offprints-and-reprints/77/) · [Four Papers on Probability, Memoirs of the American Mathematical Society 6 (1951)](https://digitalcommons.rockefeller.edu/pamphlets-offprints-and-reprints/77/) · Indirect reference · original passage unverified

Through U. Einmahl · §1, Theorem (Donsker), pp. 5–6, and the uniform norm after (1.2), p. 6

Einmahl names Donsker for the vector invariance principle. The factor 1/d follows from the simple symmetric step law. Each step changes just one coordinate, chosen uniformly.

**Source status** · The earlier results marked indirect are described through the cited accounts.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Einmahl · Comets and Yoshida · Lacoin**. Donsker’s theorem and polymer diffusivity. Einmahl, §1, pp. 5–6 · Comets and Yoshida, Theorem 5.1, (5.2)–(5.3) and Remark 5.1, p. 1759 · Lacoin, Theorem 1.1, p. 2. Comparison from the recorded source review. Einmahl describes the reference walk limit. The polymer result of Comets and Yoshida concerns simple random walk in dimension at least three under weak disorder. For a fixed bounded continuous function, it gives convergence in probability over the environment, both at terminal time n and in infinite volume.

- U. Einmahl · [A new strong invariance principle for sums of independent random vectors](https://www.mathnet.ru/eng/znsl3149) · [Zap. Nauchn. Sem. POMI 364 (2009), 5–31. Translation in Journal of Mathematical Sciences 163(4) (2010), 311–327](https://www.mathnet.ru/eng/znsl3149) · [Passage](https://www.mathnet.ru/eng/znsl3149)

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

- Hubert Lacoin · [A short proof of diffusivity for the directed polymers in the weak disorder phase](https://doi.org/10.1214/25-ecp693) · [Electronic Communications in Probability 30 (2025), paper 42, 1–6](https://doi.org/10.1214/25-ecp693) · [arXiv 2410.07068v2](https://arxiv.org/pdf/2410.07068v2) · [Passage](https://doi.org/10.1214/25-ecp693)

## Proof idea

Opposite unit steps cancel in the mean. Two distinct coordinates never move together, so the off-diagonal products vanish. The square of one coordinate equals the indicator that its direction was chosen, with probability one divided by the dimension.

## Lean implementation

The reference walk proof adapts scalar tightness and block arguments from ATLAS by Meta Platforms, Inc. and affiliates, with AutoformBot credit. Four adaptations retain a separate notice. The polymer transfer is local.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/paths-limit.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.simpleSymmetricStepDistribution_referenceWalkCovariance.json)
