# Definition 8.1 · Ratio of the log moment generating function to its argument

[Numbered index](../numbers.html#n8.1) · [DP, Definition 8.1]

Reader’s guide · Gaussian disorder and logarithms · definition · Source checks of 25 December 2026

```lean
import DirectedPolymer.GaussianConvexity.Critical2DKPZ.Definitions.LogMGFRatio
#check Critical2DKPZ.logMGFRatio
```

[Dependency map](../maps/Critical2DKPZ.logMGFRatio.html) · [Text](../maps/Critical2DKPZ.logMGFRatio.md) · [Data](../maps/Critical2DKPZ.logMGFRatio.json)

## Mathematical statement

**Assumptions**

For a probabilistic reading take a probability measure μ. At q = 0 assume F is integrable. At other q require a positive finite integral of exp(qF).

For a random variable F, divide log E[exp(qF)] by q when q ≠ 0. At q = 0 use the mean of F. Check finiteness of the relevant integrals when applying this definition.

## Setting and notation

- Here F is a real random variable and q is the parameter of the exponential moment. This entry fixes a convention at q = 0.

## Scope

- This selection includes only the definition. The candidate uses the namespace Critical2DKPZ. There is no claim here about Gaussian convexity or convergence at zero.
- To compare the definitions, take the same one-site law ν and the identity random variable. At zero the logarithmic ratio is the mean, while annealed free energy is zero. For q ≠ 0 with finite exponential moment the ratio equals the annealed free energy divided by q.
- In Lean compare `Critical2DKPZ.logMGFRatio ν id q` with `q⁻¹ * (DirectedPolymer.annealedFreeEnergy ν q).toReal` for q ≠ 0. Prove that the exponential integral is positive and finite, identify the real and extended integrals and convert the logarithm to a real value. If the random variable lives on another space, first transfer its integral to its law. This is a guide to the conversion. No theorem performing it is supplied here.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.GaussianConvexity.Critical2DKPZ.Definitions.LogMGFRatio

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.GaussianConvexity.Critical2DKPZ.Definitions.LogMGFRatio
```

## Evaluate the logarithmic ratio at zero

Open the namespace of this particular definition. The branch at zero uses the integral directly.

```lean
import DirectedPolymer.GaussianConvexity.Critical2DKPZ.Definitions.LogMGFRatio

open MeasureTheory

example {E : Type} [MeasurableSpace E] (μ : Measure E) (F : E → ℝ) :
    Critical2DKPZ.logMGFRatio μ F 0 = ∫ x, F x ∂μ := by
  simp [Critical2DKPZ.logMGFRatio]
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
def logMGFRatio {E : Type*} [MeasurableSpace E] (μ : Measure E) (F : E → ℝ) (q : ℝ) : ℝ :=
  if q = 0 then ∫ x, F x ∂μ else q⁻¹ * Real.log (∫ x, Real.exp (q * F x) ∂μ)
```

## Related results

- [Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · Paths and partition functions
- [Theorem 5.8 · Moments of the product density for exponential tilting](../results/DirectedPolymer.integrable_finiteEnvironmentTiltDensity_rpow_and_integral_eq.md) · Free energy and critical points

## Cite this result

[DP, Definition 8.1] · `\cite[Definition~8.1]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Definition 8.1 in the bibliography](../bibliography.html?q=8.1)

- [Quentin Berger and coauthors · Equation (3.1) (BCC+26)](../bibliography.html#BCC+26-r1)
- [Wei-Kuo Chen · Theorem 1 (Che26)](../bibliography.html#Che26-r1)

This definition records how the logarithm of an exponential moment is divided by the parameter, including its value at zero. Convexity of that function needs further hypotheses.

**Convention** · Quentin Berger, Francesco Caravenna, Jeremy Clark, Alexander Dunlap, Yu Gu, Ziyang Liu, Shuta Nakajima, Rongfeng Sun, Li-Cheng Tsai, Zuodi Xie, Nikos Zygouras · [The Critical 2D KPZ Process](https://arxiv.org/pdf/2610.31614v1) · Preprint · publication unconfirmed as of 2026-12-27 · [arXiv 2610.31614v1](https://arxiv.org/pdf/2610.31614v1)

§3.1, (3.1) and Theorem 3.1, p. 16

Equation (3.1) gives the ratio and its value at zero. The convexity assertion of Theorem 3.1 requires additional hypotheses.

**Convention** · Wei-Kuo Chen · [A Gaussian convexity for logarithmic moment generating functions with applications in spin glasses](https://doi.org/10.1214/24-aihp1527) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 62(1) (2026), 195–206](https://doi.org/10.1214/24-aihp1527) · Published text · [arXiv 2311.08351v2](https://arxiv.org/pdf/2311.08351v2)

Published version · Theorem 1, p. 195 · arXiv 2311.08351v2 · Theorem 1, pp. 1–2 · The definition and the hypotheses agree in the two editions.

The ratio at zero is defined as the mean. Chen proves convexity for a convex function of a standard Gaussian vector with all positive exponential moments. The library definition alone imposes none of those hypotheses.

**Source status** · At least one cited work is available here as a preprint with publication status unconfirmed.

## Other comparisons for the topic

Convention. Compare the settings before attributing a full Lean statement to a cited work.

**Q. Berger and coauthors**. The Critical 2D KPZ Process. 2610.31614v1 · §3.1, (3.1) and Theorem 3.1, p. 16. Passage checked. The definition gives the logarithmic ratio and its value at zero. The convexity theorem concerns a convex function of a finite-dimensional Gaussian vector with exponential moments of all positive orders. The library selection here contains only the definition, for a general measure.

- Quentin Berger, Francesco Caravenna, Jeremy Clark, Alexander Dunlap, Yu Gu, Ziyang Liu, Shuta Nakajima, Rongfeng Sun, Li-Cheng Tsai, Zuodi Xie, Nikos Zygouras · [The Critical 2D KPZ Process](https://arxiv.org/pdf/2610.31614v1) · Preprint · publication unconfirmed as of 2026-12-26 · [arXiv 2610.31614v1](https://arxiv.org/pdf/2610.31614v1) · [Passage](https://arxiv.org/pdf/2610.31614v1#page=16)

**W.-K. Chen**. A Gaussian convexity for logarithmic moment generating functions with applications in spin glasses. Theorem 1, p. 195. Passage checked. Chen defines the value at zero as the mean. The convexity assertion assumes a convex function of a standard Gaussian vector and all positive exponential moments. The definition here is more general.

- Wei-Kuo Chen · [A Gaussian convexity for logarithmic moment generating functions with applications in spin glasses](https://doi.org/10.1214/24-aihp1527) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 62(1) (2026), 195–206](https://doi.org/10.1214/24-aihp1527) · [arXiv 2311.08351v2](https://arxiv.org/pdf/2311.08351v2) · [Passage](https://doi.org/10.1214/24-aihp1527)

## Lean implementation

This definition comes from Scott Armstrong’s Critical2DKPZ formalization, revision f1c98dacb2a83737096bd976019dfa2c5986ee5a. The source inventory records no changes. See the original citation file for the formalization, paper and note.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/logarithms.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](Critical2DKPZ.logMGFRatio.json)
