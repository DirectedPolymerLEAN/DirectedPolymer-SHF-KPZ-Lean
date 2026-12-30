# Theorem 15.8 · Laws of convex functions of Gaussian vectors

[Numbered index](../numbers.html#n15.8) · [DP, Theorem 15.8]

Reader’s guide · Site weights, Gaussian disorder and concentration · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.GaussianConvexity.G1
#check DirectedPolymer.isEhrhardType_map_of_convex_gaussian
```

[Dependency map](../maps/DirectedPolymer.isEhrhardType_map_of_convex_gaussian.html) · [Text](../maps/DirectedPolymer.isEhrhardType_map_of_convex_gaussian.md) · [Data](../maps/DirectedPolymer.isEhrhardType_map_of_convex_gaussian.json)

## Mathematical statement

**Assumptions**

Use a real-valued convex function on the stated finite-dimensional Euclidean space with the indicated Gaussian law.

Every real-valued convex function on a finite-dimensional Euclidean space sends a Gaussian law to a law of Ehrhard type. The Gaussian coordinates may be dependent.

## Comparison with the literature

**Different hypotheses or conclusions**

Convex Gaussian images satisfy the distributional condition using strict sublevel sets. An affine change of variables covers singular Gaussian vectors, and a constant image gives a point mass.

**Outstanding reference question**

- For works marked “publication unconfirmed”, the references identify the preprint versions used. The search on 28 December 2026 did not establish a published version.
- Compare the threshold in (8) and the approximation before (13) with the published chapter.

[Compare by topic](../comparisons.html#n15.8)

## Setting and notation

- A law of Ehrhard type is described by its distribution function relative to the standard normal distribution, with point masses allowed.

## Scope

- Check the moment normalization separately. These results concern the law of a real variable and do not require a polymer.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.GaussianConvexity.G1

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.GaussianConvexity.G1
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem isEhrhardType_map_of_convex_gaussian : (
∀ {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsGaussian μ]
  (F : EuclideanSpace ℝ (Fin d) → ℝ), ConvexOn ℝ Set.univ F →
  IsEhrhardType (μ.map F)
)
```

## Related results

- [Definition 15.7 · Real probability laws of Ehrhard type](../results/Critical2DKPZ.IsEhrhardType.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.9 · Gaussian representation of laws of Ehrhard type](../results/DirectedPolymer.isEhrhardType_iff_exists_monotone_convex.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.1 · Real moments of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_real_moment.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.2 · Derivative of normalized finite-volume free energy in Gaussian disorder](../results/DirectedPolymer.hasDerivAt_normalizedFiniteFreeEnergy_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.3 · Explicit exponential moment bound for the centered log partition function](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le_explicit.md) · Site weights, Gaussian disorder and concentration

## Cite this result

[DP, Theorem 15.8] · `\cite[Theorem~15.8]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 15.8 in the bibliography](../bibliography.html?q=15.8)

- [Quentin Berger and coauthors · Definition 3.5 and Lemma 3.6 (BCC+26)](../bibliography.html#BCC+26-r3)
- [Antoine Ehrhard · Theorems 3.2 and 4.1 (Ehr83)](../bibliography.html#Ehr83-r1)
- [Maite Fernández-Unzueta, James Melbourne, Gerardo Palafox-Castillo · Lemma 3.1 (FMP25)](../bibliography.html#FMP25-r1)
- [Ziyang Liu, Zuodi Xie · Corollary 2.2 (LX26)](../bibliography.html#LX26-r1)
- [Joe Neeman, Grigoris Paouris · Corollary 4.2 and Lemma 4.5 (NP20)](../bibliography.html#NP20-r1)

Ehrhard’s Theorem 4.1 proves convexity of the increasing Gaussian rearrangement. The distribution comparison here includes a constant image and uses strict sublevel sets.

**Comparison** · Quentin Berger, Francesco Caravenna, Jeremy Clark, Alexander Dunlap, Yu Gu, Ziyang Liu, Shuta Nakajima, Rongfeng Sun, Li-Cheng Tsai, Zuodi Xie, Nikos Zygouras · [The Critical 2D KPZ Process](https://arxiv.org/pdf/2610.31614v1) · Preprint · publication unconfirmed as of 2026-12-27 · [arXiv 2610.31614v1](https://arxiv.org/pdf/2610.31614v1)

Definition 3.5 and Lemma 3.6, p. 18

Constants are explicitly included. The law is tested with strict sublevel sets.

**Earlier argument** · Antoine Ehrhard · [Symétrisation dans l’espace de Gauss](https://doi.org/10.7146/math.scand.a-12035) · [Mathematica Scandinavica 53 (1983), 281–301](https://doi.org/10.7146/math.scand.a-12035) · [Article text](https://www.mscand.dk/article/download/12035/10051#page=16)

Theorem 3.2, (3.2.1), p. 292, and Theorem 4.1, (4.1.2) and proof, p. 296

For a convex function, Ehrhard uses convex sublevel sets to prove that its increasing Gaussian rearrangement is convex. The proof uses the non-strict distribution function.

**Interpolation method for the set inequality** · Joe Neeman, Grigoris Paouris · [An Interpolation Proof of Ehrhard’s Inequality](https://doi.org/10.1007/978-3-030-46762-3_12) · [Geometric Aspects of Functional Analysis, Lecture Notes in Mathematics 2266 (2020), 263–278](https://doi.org/10.1007/978-3-030-46762-3_12) · [Passage checked in arXiv 1605.07233v1](https://arxiv.org/pdf/1605.07233v1)

(1), p. 1, and §4, (8), p. 7, Corollary 4.2, p. 10, Lemma 4.5, p. 12, and (13), p. 13 · Locations in arXiv 1605.07233v1. The threshold in (8) and the approximation before (13) refer only to this preprint. The published chapter has not been compared.

Neeman and Paouris give an interpolation argument for Ehrhard’s inequality for Gaussian measures. The library applies the set inequality to strict sublevel sets of a convex function and treats constant images separately. Its proof uses compact subsets and continuous functions of distance.

**Comparison** · Maite Fernández-Unzueta, James Melbourne, Gerardo Palafox-Castillo · [On Convex Functions of Gaussian Variables](https://arxiv.org/pdf/2510.06676v1) · Preprint · publication unconfirmed as of 2026-12-27 · [arXiv 2510.06676v1](https://arxiv.org/pdf/2510.06676v1)

Lemma 3.1, p. 4

The distribution function here uses strict sublevel sets of a convex function. A possibly singular Gaussian vector is an affine image of a standard Gaussian vector. Composing the convex function with that affine map preserves convexity.

**Comparison** · Ziyang Liu, Zuodi Xie · [Moments Comparison Inequalities for Critical 2d Stochastic Heat Flow, Polymers and GMC](https://arxiv.org/pdf/2609.12820v1) · Preprint · publication unconfirmed as of 2026-12-27 · [arXiv 2609.12820v1](https://arxiv.org/pdf/2609.12820v1) · [Version 2](https://arxiv.org/pdf/2609.12820v2)

Corollary 2.2, pp. 12–14 in v1 and pp. 13–15 in v2

The comparison uses strict sublevel sets of a convex function. The library includes the case of a constant image.

**Source status** · The preprint locations have been checked in the indicated versions. Published numbering is unconfirmed for those passages. At least one cited work is available here as a preprint with publication status unconfirmed.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Berger and coauthors · Chen · Liu and Xie · Fernández-Unzueta, Melbourne and Palafox-Castillo**. Convex functions of Gaussian vectors and Ehrhard’s inequality. 2610.31614v1, §§3.1–3.3 · Chen, Theorem 1, p. 195, and Theorem 2, part 1, (1), p. 196 · Liu and Xie, §§2–3 · Fernández-Unzueta, Melbourne and Palafox-Castillo, 2510.06676v1, for the distribution function comparison. Comparison from the recorded source review. Check the convention for point masses and the interval of finite exponential moments. For the centered bound on the negative half-line, Chen assumes square integrability of a convex function of a Gaussian vector. The remaining bounds use the library’s hypotheses on the law.

- Quentin Berger, Francesco Caravenna, Jeremy Clark, Alexander Dunlap, Yu Gu, Ziyang Liu, Shuta Nakajima, Rongfeng Sun, Li-Cheng Tsai, Zuodi Xie, Nikos Zygouras · [The Critical 2D KPZ Process](https://arxiv.org/pdf/2610.31614v1) · Preprint · publication unconfirmed as of 2026-12-26 · [arXiv 2610.31614v1](https://arxiv.org/pdf/2610.31614v1) · [Passage](https://arxiv.org/pdf/2610.31614v1#page=16)

- Wei-Kuo Chen · [A Gaussian convexity for logarithmic moment generating functions with applications in spin glasses](https://doi.org/10.1214/24-aihp1527) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 62(1) (2026), 195–206](https://doi.org/10.1214/24-aihp1527) · [arXiv 2311.08351v2](https://arxiv.org/pdf/2311.08351v2) · [Passage](https://doi.org/10.1214/24-aihp1527)

- Ziyang Liu, Zuodi Xie · [Moments Comparison Inequalities for Critical 2d Stochastic Heat Flow, Polymers and GMC](https://arxiv.org/pdf/2609.12820v1) · Preprint · publication unconfirmed as of 2026-12-26 · [arXiv 2609.12820v1](https://arxiv.org/pdf/2609.12820v1) · [Version 2](https://arxiv.org/pdf/2609.12820v2) · [Passage](https://arxiv.org/pdf/2609.12820v1#page=15)

- Maite Fernández-Unzueta, James Melbourne, Gerardo Palafox-Castillo · [On Convex Functions of Gaussian Variables](https://arxiv.org/pdf/2510.06676v1) · Preprint · publication unconfirmed as of 2026-12-26 · [arXiv 2510.06676v1](https://arxiv.org/pdf/2510.06676v1) · [Passage](https://arxiv.org/pdf/2510.06676v1)

## Proof idea

Represent the Gaussian vector as an affine image of independent standard normal variables. The composition with the given function is still convex. A constant composition gives a point mass. Otherwise each strict sublevel set has probability less than one. Ehrhard’s inequality gives concavity of the standard normal quantile of this probability as a function of the level wherever the probability is positive. Compare the interpolation proof of Neeman and Paouris.

## Lean implementation

Scott Armstrong’s Critical2DKPZ implementation supplies the Gaussian convexity proofs. The library adapted imports and provided interfaces. The underlying notices and inherited credits remain applicable.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/weights.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.isEhrhardType_map_of_convex_gaussian.json)
