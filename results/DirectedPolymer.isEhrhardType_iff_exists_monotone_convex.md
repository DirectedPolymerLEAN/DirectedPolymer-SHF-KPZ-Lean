# Theorem 15.9 · Gaussian representation of laws of Ehrhard type

[Numbered index](../numbers.html#n15.9) · [DP, Theorem 15.9]

Reader’s guide · Site weights, Gaussian disorder and concentration · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.GaussianConvexity.G2
#check DirectedPolymer.isEhrhardType_iff_exists_monotone_convex
```

[Dependency map](../maps/DirectedPolymer.isEhrhardType_iff_exists_monotone_convex.html) · [Text](../maps/DirectedPolymer.isEhrhardType_iff_exists_monotone_convex.md) · [Data](../maps/DirectedPolymer.isEhrhardType_iff_exists_monotone_convex.json)

## Mathematical statement

**Assumptions**

Start with any measure on the real line. Either side of the equivalence implies that it is a probability measure.

A measure on the real line is of Ehrhard type exactly when it is the law of h(G) for a standard normal variable G and a nondecreasing convex function h on the real line. Constant functions are allowed.

## Comparison with the literature

**Corresponding formulation**

Berger and coauthors include constant laws and give a nondecreasing convex representative. Distinguish strict from non-strict sublevel sets when the law has atoms.

**Outstanding reference question**

- For works marked “publication unconfirmed”, the references identify the preprint versions used. The search on 28 December 2026 did not establish a published version.

[Compare by topic](../comparisons.html#n15.9)

## Setting and notation

- A law of Ehrhard type is described by its distribution function relative to the standard normal distribution, with point masses allowed.

## Scope

- The representation includes constants and hence point masses.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.GaussianConvexity.G2

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.GaussianConvexity.G2
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem isEhrhardType_iff_exists_monotone_convex : (
∀ (ν : Measure ℝ), IsEhrhardType ν ↔
  ∃ h : ℝ → ℝ, Monotone h ∧ ConvexOn ℝ Set.univ h ∧
    ν = (gaussianReal 0 1).map h
)
```

## Related results

- [Theorem 15.8 · Laws of convex functions of Gaussian vectors](../results/DirectedPolymer.isEhrhardType_map_of_convex_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.10 · Weak limits of laws of Ehrhard type](../results/DirectedPolymer.isEhrhardType_of_tendsto.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.1 · Real moments of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_real_moment.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.2 · Derivative of normalized finite-volume free energy in Gaussian disorder](../results/DirectedPolymer.hasDerivAt_normalizedFiniteFreeEnergy_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.3 · Explicit exponential moment bound for the centered log partition function](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le_explicit.md) · Site weights, Gaussian disorder and concentration

## Cite this result

[DP, Theorem 15.9] · `\cite[Theorem~15.9]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 15.9 in the bibliography](../bibliography.html?q=15.9)

- [Quentin Berger and coauthors · Definition 3.5 and Lemma 3.6 (BCC+26)](../bibliography.html#BCC+26-r3)
- [Antoine Ehrhard · Theorems 3.2 and 4.1 (Ehr83)](../bibliography.html#Ehr83-r1)
- [Maite Fernández-Unzueta, James Melbourne, Gerardo Palafox-Castillo · Theorem 4.3 (FMP25)](../bibliography.html#FMP25-r2)
- [Ziyang Liu, Zuodi Xie · Definition 2.4 and Lemma 2.5 (LX26)](../bibliography.html#LX26-r2)

Ehrhard uses the increasing rearrangement of a convex function. The converse here starts with a law and constructs a nondecreasing convex function by a generalized inverse. The conclusion is equality in distribution.

**Comparison** · Quentin Berger, Francesco Caravenna, Jeremy Clark, Alexander Dunlap, Yu Gu, Ziyang Liu, Shuta Nakajima, Rongfeng Sun, Li-Cheng Tsai, Zuodi Xie, Nikos Zygouras · [The Critical 2D KPZ Process](https://arxiv.org/pdf/2610.31614v1) · Preprint · publication unconfirmed as of 2026-12-27 · [arXiv 2610.31614v1](https://arxiv.org/pdf/2610.31614v1)

Definition 3.5 and Lemma 3.6, p. 18

Lemma 3.6 gives a nondecreasing convex representative, including the case of a constant. The distribution function uses strict sublevel sets.

**Earlier argument** · Antoine Ehrhard · [Symétrisation dans l’espace de Gauss](https://doi.org/10.7146/math.scand.a-12035) · [Mathematica Scandinavica 53 (1983), 281–301](https://doi.org/10.7146/math.scand.a-12035) · [Article text](https://www.mscand.dk/article/download/12035/10051#page=16)

Theorem 3.2, (3.2.1), p. 292, and Theorem 4.1, (4.1.2) and proof, p. 296

For a convex function, Ehrhard uses convex sublevel sets to prove that its increasing Gaussian rearrangement is convex. The proof uses the non-strict distribution function.

**Comparison** · Maite Fernández-Unzueta, James Melbourne, Gerardo Palafox-Castillo · [On Convex Functions of Gaussian Variables](https://arxiv.org/pdf/2510.06676v1) · Preprint · publication unconfirmed as of 2026-12-27 · [arXiv 2510.06676v1](https://arxiv.org/pdf/2510.06676v1)

Theorem 4.3, p. 6

The theorem uses non-strict sublevel sets and a convex representative. The distinction between strict and non-strict inequalities matters at atoms, for example when a convex function is constant on an interval.

**Comparison** · Ziyang Liu, Zuodi Xie · [Moments Comparison Inequalities for Critical 2d Stochastic Heat Flow, Polymers and GMC](https://arxiv.org/pdf/2609.12820v1) · Preprint · publication unconfirmed as of 2026-12-27 · [arXiv 2609.12820v1](https://arxiv.org/pdf/2609.12820v1) · [Version 2](https://arxiv.org/pdf/2609.12820v2)

Lemma 2.5, pp. 12–14 in v1 and pp. 13–15 in v2

The representation concerns laws with support unbounded above. A constant represents a point mass in the library.

**Source status** · At least one cited work is available here as a preprint with publication status unconfirmed.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Berger and coauthors · Chen · Liu and Xie · Fernández-Unzueta, Melbourne and Palafox-Castillo**. Convex functions of Gaussian vectors and Ehrhard’s inequality. 2610.31614v1, §§3.1–3.3 · Chen, Theorem 1, p. 195, and Theorem 2, part 1, (1), p. 196 · Liu and Xie, §§2–3 · Fernández-Unzueta, Melbourne and Palafox-Castillo, 2510.06676v1, for the distribution function comparison. Comparison from the recorded source review. Check the convention for point masses and the interval of finite exponential moments. For the centered bound on the negative half-line, Chen assumes square integrability of a convex function of a Gaussian vector. The remaining bounds use the library’s hypotheses on the law.

- Quentin Berger, Francesco Caravenna, Jeremy Clark, Alexander Dunlap, Yu Gu, Ziyang Liu, Shuta Nakajima, Rongfeng Sun, Li-Cheng Tsai, Zuodi Xie, Nikos Zygouras · [The Critical 2D KPZ Process](https://arxiv.org/pdf/2610.31614v1) · Preprint · publication unconfirmed as of 2026-12-26 · [arXiv 2610.31614v1](https://arxiv.org/pdf/2610.31614v1) · [Passage](https://arxiv.org/pdf/2610.31614v1#page=16)

- Wei-Kuo Chen · [A Gaussian convexity for logarithmic moment generating functions with applications in spin glasses](https://doi.org/10.1214/24-aihp1527) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 62(1) (2026), 195–206](https://doi.org/10.1214/24-aihp1527) · [arXiv 2311.08351v2](https://arxiv.org/pdf/2311.08351v2) · [Passage](https://doi.org/10.1214/24-aihp1527)

- Ziyang Liu, Zuodi Xie · [Moments Comparison Inequalities for Critical 2d Stochastic Heat Flow, Polymers and GMC](https://arxiv.org/pdf/2609.12820v1) · Preprint · publication unconfirmed as of 2026-12-26 · [arXiv 2609.12820v1](https://arxiv.org/pdf/2609.12820v1) · [Version 2](https://arxiv.org/pdf/2609.12820v2) · [Passage](https://arxiv.org/pdf/2609.12820v1#page=15)

- Maite Fernández-Unzueta, James Melbourne, Gerardo Palafox-Castillo · [On Convex Functions of Gaussian Variables](https://arxiv.org/pdf/2510.06676v1) · Preprint · publication unconfirmed as of 2026-12-26 · [arXiv 2510.06676v1](https://arxiv.org/pdf/2510.06676v1) · [Passage](https://arxiv.org/pdf/2510.06676v1)

## Proof idea

Apply the standard normal distribution function, followed by the generalized inverse of the target distribution function. This nondecreasing transform of a standard normal variable has the required law. The concavity condition on strict sublevel probabilities makes the transform convex. Conversely, for a nonconstant nondecreasing convex function the right endpoints of its nonempty strict sublevel intervals are concave in the level. This gives the Ehrhard property. Constant functions give point masses.

## Lean implementation

Scott Armstrong’s Critical2DKPZ implementation supplies the Gaussian convexity proofs. The library adapted imports and provided interfaces. The underlying notices and inherited credits remain applicable.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/weights.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.isEhrhardType_iff_exists_monotone_convex.json)
