# Definition 15.7 · Real probability laws of Ehrhard type

[Numbered index](../numbers.html#n15.7) · [DP, Definition 15.7]

Reader’s guide · Site weights, Gaussian disorder and concentration · definition · Source checks of 25 December 2026

```lean
import DirectedPolymer.GaussianConvexity.Critical2DKPZ.Definitions.IsEhrhardType
#check Critical2DKPZ.IsEhrhardType
```

[Dependency map](../maps/Critical2DKPZ.IsEhrhardType.html) · [Text](../maps/Critical2DKPZ.IsEhrhardType.md) · [Data](../maps/Critical2DKPZ.IsEhrhardType.json)

## Mathematical statement

**Assumptions**

Use a probability measure on the real line. For a limit use weak convergence to a probability law. For a moment bound impose the Ehrhard property and the normalization in the statement.

A probability law on the real line is of Ehrhard type if it is a point mass or satisfies the following condition. For every real a, the probability of X < a is less than one. Wherever this probability is positive, applying the inverse standard normal distribution function to it gives a concave function of a.

## Setting and notation

- A law of Ehrhard type is described by its distribution function relative to the standard normal distribution, with point masses allowed.

## Scope

- Check the moment normalization separately. These results concern the law of a real variable and do not require a polymer.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.GaussianConvexity.Critical2DKPZ.Definitions.IsEhrhardType

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.GaussianConvexity.Critical2DKPZ.Definitions.IsEhrhardType
import DirectedPolymer.Frozen.GaussianConvexity.G1
import DirectedPolymer.Frozen.GaussianConvexity.G2
import DirectedPolymer.Frozen.GaussianConvexity.G3
import DirectedPolymer.Frozen.GaussianConvexity.G4
import DirectedPolymer.Frozen.GaussianConvexity.M1
import DirectedPolymer.Frozen.GaussianPartitionFunction.P3
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
def IsEhrhardType (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
  ((∃ c, μ = Measure.dirac c) ∨
  ((∀ a, μ (Set.Iio a) < 1) ∧
    ∃ g : ℝ → ℝ, ConcaveOn ℝ {a | 0 < μ (Set.Iio a)} g ∧
      ∀ a, 0 < μ (Set.Iio a) → (μ (Set.Iio a)).toReal = cdf (gaussianReal 0 1) (g a)))
```

## Related results

- [Theorem 15.8 · Laws of convex functions of Gaussian vectors](../results/DirectedPolymer.isEhrhardType_map_of_convex_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.1 · Real moments of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_real_moment.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.2 · Derivative of normalized finite-volume free energy in Gaussian disorder](../results/DirectedPolymer.hasDerivAt_normalizedFiniteFreeEnergy_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.3 · Explicit exponential moment bound for the centered log partition function](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le_explicit.md) · Site weights, Gaussian disorder and concentration

## Cite this result

[DP, Definition 15.7] · `\cite[Definition~15.7]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Definition 15.7 in the bibliography](../bibliography.html?q=15.7)

- [Quentin Berger and coauthors · Lemma 3.2 and Remark 3.7 (BCC+26)](../bibliography.html#BCC+26-r2)
- [Antoine Ehrhard · Theorems 3.2 and 4.1 (Ehr83)](../bibliography.html#Ehr83-r1)
- [Ziyang Liu, Zuodi Xie · Definition 2.4 and Lemma 2.5 (LX26)](../bibliography.html#LX26-r2)

Berger and coauthors explicitly include constant variables. This convention includes point masses.

**Convention** · Quentin Berger, Francesco Caravenna, Jeremy Clark, Alexander Dunlap, Yu Gu, Ziyang Liu, Shuta Nakajima, Rongfeng Sun, Li-Cheng Tsai, Zuodi Xie, Nikos Zygouras · [The Critical 2D KPZ Process](https://arxiv.org/pdf/2610.31614v1) · Preprint · publication unconfirmed as of 2026-12-27 · [arXiv 2610.31614v1](https://arxiv.org/pdf/2610.31614v1)

Definition 3.5 and Lemma 3.6, p. 18

Definition 3.5 explicitly allows a point mass. In the other case the distribution function uses strict sublevel sets.

**Convention** · Ziyang Liu, Zuodi Xie · [Moments Comparison Inequalities for Critical 2d Stochastic Heat Flow, Polymers and GMC](https://arxiv.org/pdf/2609.12820v1) · Preprint · publication unconfirmed as of 2026-12-27 · [arXiv 2609.12820v1](https://arxiv.org/pdf/2609.12820v1) · [Version 2](https://arxiv.org/pdf/2609.12820v2)

Definition 2.4, pp. 12–14 in v1 and pp. 13–15 in v2

This class requires support unbounded above. The library also includes point masses.

**Earlier argument** · Antoine Ehrhard · [Symétrisation dans l’espace de Gauss](https://doi.org/10.7146/math.scand.a-12035) · [Mathematica Scandinavica 53 (1983), 281–301](https://doi.org/10.7146/math.scand.a-12035) · [Article text](https://www.mscand.dk/article/download/12035/10051#page=16)

Theorem 3.2, (3.2.1), p. 292, and Theorem 4.1, (4.1.2) and proof, p. 296

For a convex function, Ehrhard uses convex sublevel sets to prove that its increasing Gaussian rearrangement is convex. The proof uses the non-strict distribution function.

**Source status** · At least one cited work is available here as a preprint with publication status unconfirmed.

## Other comparisons for the topic

Definition and convention. Compare the settings before attributing a full Lean statement to a cited work.

**Berger and coauthors · Chen · Liu and Xie · Fernández-Unzueta, Melbourne and Palafox-Castillo**. Convex functions of Gaussian vectors and Ehrhard’s inequality. 2610.31614v1, §§3.1–3.3 · Chen, Theorem 1, p. 195, and Theorem 2, part 1, (1), p. 196 · Liu and Xie, §§2–3 · Fernández-Unzueta, Melbourne and Palafox-Castillo, 2510.06676v1, for the distribution function comparison. Comparison from the recorded source review. Check the convention for point masses and the interval of finite exponential moments. For the centered bound on the negative half-line, Chen assumes square integrability of a convex function of a Gaussian vector. The remaining bounds use the library’s hypotheses on the law.

- Quentin Berger, Francesco Caravenna, Jeremy Clark, Alexander Dunlap, Yu Gu, Ziyang Liu, Shuta Nakajima, Rongfeng Sun, Li-Cheng Tsai, Zuodi Xie, Nikos Zygouras · [The Critical 2D KPZ Process](https://arxiv.org/pdf/2610.31614v1) · Preprint · publication unconfirmed as of 2026-12-26 · [arXiv 2610.31614v1](https://arxiv.org/pdf/2610.31614v1) · [Passage](https://arxiv.org/pdf/2610.31614v1#page=16)

- Wei-Kuo Chen · [A Gaussian convexity for logarithmic moment generating functions with applications in spin glasses](https://doi.org/10.1214/24-aihp1527) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 62(1) (2026), 195–206](https://doi.org/10.1214/24-aihp1527) · [arXiv 2311.08351v2](https://arxiv.org/pdf/2311.08351v2) · [Passage](https://doi.org/10.1214/24-aihp1527)

- Ziyang Liu, Zuodi Xie · [Moments Comparison Inequalities for Critical 2d Stochastic Heat Flow, Polymers and GMC](https://arxiv.org/pdf/2609.12820v1) · Preprint · publication unconfirmed as of 2026-12-26 · [arXiv 2609.12820v1](https://arxiv.org/pdf/2609.12820v1) · [Version 2](https://arxiv.org/pdf/2609.12820v2) · [Passage](https://arxiv.org/pdf/2609.12820v1#page=15)

- Maite Fernández-Unzueta, James Melbourne, Gerardo Palafox-Castillo · [On Convex Functions of Gaussian Variables](https://arxiv.org/pdf/2510.06676v1) · Preprint · publication unconfirmed as of 2026-12-26 · [arXiv 2510.06676v1](https://arxiv.org/pdf/2510.06676v1) · [Passage](https://arxiv.org/pdf/2510.06676v1)

## Lean implementation

Scott Armstrong’s Critical2DKPZ implementation supplies the Gaussian convexity proofs. The library adapted imports and provided interfaces. The underlying notices and inherited credits remain applicable.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/weights.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](Critical2DKPZ.IsEhrhardType.json)
