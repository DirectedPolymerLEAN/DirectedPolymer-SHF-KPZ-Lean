# Theorem 17.22 · Finite-dimensional convergence of the rescaled walk

[Numbered index](../numbers.html#n17.22) · [DP, Theorem 17.22]

Reader’s guide · Invariance principles and Brownian motion · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.rescaledWalkPath_finiteDimensional_tendsto
```

[Dependency map](../maps/DirectedPolymer.rescaledWalkPath_finiteDimensional_tendsto.html) · [Text](../maps/DirectedPolymer.rescaledWalkPath_finiteDimensional_tendsto.md) · [Data](../maps/DirectedPolymer.rescaledWalkPath_finiteDimensional_tendsto.json)

## Mathematical statement

**Assumptions**

Use the stated covariance matrix for the definition of a Brownian law. For the invariance principle use a lattice step law with finite second moments in every coordinate.

With finite coordinate second moments, fix a finite list of observation times in [0,1]. As n grows, the positions of the centered, interpolated walk divided by √n converge jointly in distribution to a centered Gaussian vector. The covariance between coordinates i and j observed at s and t is min(s,t) times the covariance of those coordinates in one step. The matrix is positive semidefinite. Times may be unordered or repeated, and the list may be empty.

## Comparison with the literature

**Corresponding formulation**

Einmahl supplies the vector invariance principle for comparison. The library separates the covariance, finite-dimensional convergence, tightness and identification of the limiting law.

**Outstanding reference question**

- Check the 1951 theorem for dimension, normalization, path construction, mode of convergence and permitted functions.

[Compare by topic](../comparisons.html#n17.22)

## Setting and notation

- Observe the first n steps. Subtract the mean displacement, interpolate linearly and divide by √n. The topology on continuous paths on [0,1] is uniform convergence.

## Scope

- The reference walk is viewed under its own probability law. The simple symmetric specialization uses covariance equal to the identity divided by the dimension.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.Donsker.A2

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Donsker
import DirectedPolymer.AlmostSureInvariance
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem rescaledWalkPath_finiteDimensional_tendsto : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (h₂ : ∀ i : Fin d.val, MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure)
  (k : ℕ) (t : Fin k → Set.Icc (0 : ℝ) 1),
  let c := fun i : Fin d.val => ∫ z : LatticeSite d, (z i : ℝ) ∂p.toMeasure
  let K : Matrix (Fin k × Fin d.val) (Fin k × Fin d.val) ℝ :=
    Matrix.of fun a b => min (t a.1).val (t b.1).val *
      referenceWalkCovariance p h₂ a.2 b.2
  letI : IsProbabilityMeasure (referenceWalkIncrementLaw p) := by
    unfold referenceWalkIncrementLaw
    infer_instance
  K.PosSemidef ∧
    TendstoInDistribution
      (fun n b => WithLp.toLp 2 (fun a : Fin k × Fin d.val =>
        rescaledWalkPath c (fun j => Real.sqrt j) n b (t a.1) a.2))
      atTop id (fun _ => referenceWalkIncrementLaw p) (multivariateGaussian 0 K)
)
```

## Related results

- [Theorem 17.21 · Variance of a linear functional of one increment](../results/DirectedPolymer.referenceWalkCovariance_posSemidef_and_variance.md) · Invariance principles and Brownian motion
- [Theorem 17.23 · Tightness of the rescaled walk on continuous paths](../results/DirectedPolymer.rescaledWalkPath_isTightMeasureSet.md) · Invariance principles and Brownian motion
- [Theorem 17.1 · Finite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.2 · Infinite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.3 · Almost sure Brownian limit of finite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · Invariance principles and Brownian motion

## Cite this result

[DP, Theorem 17.22] · `\cite[Theorem~17.22]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 17.22 in the bibliography](../bibliography.html?q=17.22)

- [Monroe D. Donsker · [Ein09] · §1, Theorem (Donsker), pp. 5–6, and the uniform norm after (1.2), p. 6 (Don51)](../bibliography.html#Don51-sa)
- [U. Einmahl · §1, Theorem (Donsker), pp. 5–6, and the uniform norm after (1.2), p. 6 (Ein09)](../bibliography.html#Ein09-sa)

The finite-dimensional limit is one part of the path convergence theorem. The historical reference is identified through Einmahl.

**Comparison** · U. Einmahl · [A new strong invariance principle for sums of independent random vectors](https://www.mathnet.ru/eng/znsl3149) · [Zap. Nauchn. Sem. POMI 364 (2009), 5–31. Translation in Journal of Mathematical Sciences 163(4) (2010), 311–327](https://www.mathnet.ru/eng/znsl3149) · Published text

§1, Theorem (Donsker), pp. 5–6, and the uniform norm after (1.2), p. 6

Einmahl states convergence of linearly interpolated sums of centered independent identically distributed vectors with finite second moment, using the uniform norm. For singular covariance one can apply the theorem on its range and include that subspace in the original space. Zero covariance gives the zero path.

**Historical lead** · Monroe D. Donsker · [An invariance principle for certain probability limit theorems](https://digitalcommons.rockefeller.edu/pamphlets-offprints-and-reprints/77/) · [Four Papers on Probability, Memoirs of the American Mathematical Society 6 (1951)](https://digitalcommons.rockefeller.edu/pamphlets-offprints-and-reprints/77/) · Indirect reference · original passage unverified

Through U. Einmahl · §1, Theorem (Donsker), pp. 5–6, and the uniform norm after (1.2), p. 6

Einmahl names Donsker for the vector invariance principle. Evaluation at a finite list of times is continuous for the uniform norm. The path limit gives the joint limit, with covariance given by the earlier time times the increment covariance.

**Source status** · The earlier results marked indirect are described through the cited accounts.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Einmahl · Comets and Yoshida · Lacoin**. Donsker’s theorem and polymer diffusivity. Einmahl, §1, pp. 5–6 · Comets and Yoshida, Theorem 5.1, (5.2)–(5.3) and Remark 5.1, p. 1759 · Lacoin, Theorem 1.1, p. 2. Comparison from the recorded source review. Einmahl describes the reference walk limit. The polymer result of Comets and Yoshida concerns simple random walk in dimension at least three under weak disorder. For a fixed bounded continuous function, it gives convergence in probability over the environment, both at terminal time n and in infinite volume.

- U. Einmahl · [A new strong invariance principle for sums of independent random vectors](https://www.mathnet.ru/eng/znsl3149) · [Zap. Nauchn. Sem. POMI 364 (2009), 5–31. Translation in Journal of Mathematical Sciences 163(4) (2010), 311–327](https://www.mathnet.ru/eng/znsl3149) · [Passage](https://www.mathnet.ru/eng/znsl3149)

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

- Hubert Lacoin · [A short proof of diffusivity for the directed polymers in the weak disorder phase](https://doi.org/10.1214/25-ecp693) · [Electronic Communications in Probability 30 (2025), paper 42, 1–6](https://doi.org/10.1214/25-ecp693) · [arXiv 2410.07068v2](https://arxiv.org/pdf/2410.07068v2) · [Passage](https://doi.org/10.1214/25-ecp693)

## Proof idea

Evaluation at a fixed finite list of times is continuous in the uniform topology. Apply it to convergence of the reference paths. The Brownian finite-dimensional law is Gaussian, and its covariance follows from the common time interval of each pair of observations. Repetitions cause no difficulty.

## Lean implementation

The reference walk proof adapts scalar tightness and block arguments from ATLAS by Meta Platforms, Inc. and affiliates, with AutoformBot credit. Four adaptations retain a separate notice. The polymer transfer is local.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/paths-limit.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.rescaledWalkPath_finiteDimensional_tendsto.json)
