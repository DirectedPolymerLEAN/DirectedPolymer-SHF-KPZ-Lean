# Theorem 15.12 · Moments of exponentially normalized laws of Ehrhard type

[Numbered index](../numbers.html#n15.12) · [DP, Theorem 15.12]

Reader’s guide · Site weights, Gaussian disorder and concentration · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.GaussianConvexity.M1
#check DirectedPolymer.isEhrhardType_normalized_moment_bounds
```

[Dependency map](../maps/DirectedPolymer.isEhrhardType_normalized_moment_bounds.html) · [Text](../maps/DirectedPolymer.isEhrhardType_normalized_moment_bounds.md) · [Data](../maps/DirectedPolymer.isEhrhardType_normalized_moment_bounds.json)

## Mathematical statement

**Assumptions**

Use a probability measure on the real line. For a limit use weak convergence to a probability law. For a moment bound impose the Ehrhard property and the normalization in the statement.

If X has a law of Ehrhard type and E[exp(X)] = 1, then X is square integrable and Var(X) ≤ −2E[X]. For every q ≥ 0, log E[exp(−qX)] ≤ −qE[X] + q² Var(X)/2. If M = E[exp(2X)] is finite, then −2E[X] ≤ log M and E[exp(−qX)] ≤ M^(q(q+1)/2).

## Comparison with the literature

**Deduction**

For a law of Ehrhard type, normalization alone gives square integrability, the variance bound and the centered estimate at nonpositive parameters. The last two bounds also require a finite second moment of the normalized exponential. Liu and Xie give these last two bounds.

**Outstanding reference question**

- For works marked “publication unconfirmed”, the references identify the preprint versions used. The search on 28 December 2026 did not establish a published version.
- Compare the threshold in (8) and the approximation before (13) with the published chapter.

[Compare by topic](../comparisons.html#n15.12)

## Setting and notation

- A law of Ehrhard type is described by its distribution function relative to the standard normal distribution, with point masses allowed.

## Scope

- Check the moment normalization separately. These results concern the law of a real variable and do not require a polymer.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.GaussianConvexity.M1

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.GaussianConvexity.M1
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem isEhrhardType_normalized_moment_bounds : (
∀ (ν : Measure ℝ), IsEhrhardType ν →
  (∫ x, Real.exp x ∂ν) = 1 →
  Integrable (fun x => x ^ 2) ν ∧
  Var[id; ν] ≤ -2 * (∫ x, x ∂ν) ∧
  (∀ q : ℝ, 0 ≤ q → Real.log (∫ x, Real.exp (-q * x) ∂ν) ≤
    -q * (∫ x, x ∂ν) + q ^ 2 / 2 * Var[id; ν]) ∧
  (Integrable (fun x => Real.exp (2 * x)) ν →
    -(∫ x, x ∂ν) ≤ Real.log (∫ x, Real.exp (2 * x) ∂ν) / 2 ∧
    ∀ q : ℝ, 0 ≤ q → (∫ x, Real.exp (-q * x) ∂ν) ≤
      (∫ x, Real.exp (2 * x) ∂ν) ^ (q * (q + 1) / 2))
)
```

## Related results

- [Theorem 15.13 · Moment bounds for partition functions averaged over starting sites in Gaussian disorder](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 13.20 · Exponential collision and overlap bounds for Gaussian disorder](../results/DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian.md) · Spatial covariance and meetings of two paths
- [Theorem 15.11 · Negative exponential moments of laws of Ehrhard type](../results/DirectedPolymer.integrable_exp_mul_of_isEhrhardType.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.1 · Real moments of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_real_moment.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.2 · Derivative of normalized finite-volume free energy in Gaussian disorder](../results/DirectedPolymer.hasDerivAt_normalizedFiniteFreeEnergy_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.3 · Explicit exponential moment bound for the centered log partition function](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le_explicit.md) · Site weights, Gaussian disorder and concentration

## Cite this result

[DP, Theorem 15.12] · `\cite[Theorem~15.12]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 15.12 in the bibliography](../bibliography.html?q=15.12)

- [Quentin Berger and coauthors · Lemma 3.2 and Remark 3.7 (BCC+26)](../bibliography.html#BCC+26-r2)
- [Wei-Kuo Chen · Theorem 2, part 1, equation (1) (Che26)](../bibliography.html#Che26-r2)
- [Ziyang Liu, Zuodi Xie · Theorem 2.10 (LX26)](../bibliography.html#LX26-r4)
- [Joe Neeman, Grigoris Paouris · Corollary 4.2 and Lemma 4.5 (NP20)](../bibliography.html#NP20-r1)

Chen gives the centered estimate for a square-integrable convex function of a standard Gaussian vector. Berger and coauthors give all four inequalities under their hypotheses and discuss the extension to laws of Ehrhard type. Liu and Xie give the bound on the mean and the negative moment bound. Their notation for the normalized exponential differs from ours.

**Comparison** · Quentin Berger, Francesco Caravenna, Jeremy Clark, Alexander Dunlap, Yu Gu, Ziyang Liu, Shuta Nakajima, Rongfeng Sun, Li-Cheng Tsai, Zuodi Xie, Nikos Zygouras · [The Critical 2D KPZ Process](https://arxiv.org/pdf/2610.31614v1) · Preprint · publication unconfirmed as of 2026-12-27 · [arXiv 2610.31614v1](https://arxiv.org/pdf/2610.31614v1)

Lemma 3.2, (3.2)–(3.5) and Remark 3.7, pp. 16–18

Lemma 3.2 gives all four inequalities under the hypotheses of Theorem 3.1, including finite positive exponential moments of all orders. Remark 3.7 discusses the extension to laws of Ehrhard type. The last two inequalities here require only the second moment of the exponential in addition to the assumptions for the first two.

**One-sided Gaussian moment bound** · Wei-Kuo Chen · [A Gaussian convexity for logarithmic moment generating functions with applications in spin glasses](https://doi.org/10.1214/24-aihp1527) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 62(1) (2026), 195–206](https://doi.org/10.1214/24-aihp1527) · Published text · [arXiv 2311.08351v2](https://arxiv.org/pdf/2311.08351v2)

Published version · Theorem 1, p. 195, and Theorem 2, part 1, (1), p. 196 · arXiv 2311.08351v2 · Theorem 1, pp. 1–2, and Theorem 2, part 1, (1), p. 2 · Both versions distinguish the assumption of all positive exponential moments in Theorem 1 from square integrability in Theorem 2.

For a square-integrable convex function of a standard Gaussian vector, (1) bounds the centered logarithmic moment at every nonpositive parameter. Setting the parameter to minus q gives the centered estimate here. The library treats laws of Ehrhard type and derives further inequalities from normalization at one and, when finite, the moment at two.

**Comparison** · Ziyang Liu, Zuodi Xie · [Moments Comparison Inequalities for Critical 2d Stochastic Heat Flow, Polymers and GMC](https://arxiv.org/pdf/2609.12820v1) · Preprint · publication unconfirmed as of 2026-12-27 · [arXiv 2609.12820v1](https://arxiv.org/pdf/2609.12820v1) · [Version 2](https://arxiv.org/pdf/2609.12820v2)

Theorem 2.10, (2.9) and part (1), p. 16 in v1 and p. 17 in v2

Liu and Xie use M for the normalized exponential itself. Here M denotes its second moment. For the bound on the mean, take positive order two in (2.9). For the negative moment bound, use part (1) at a strictly negative order. At order zero both sides are one. Their definition excludes constants. In the constant case allowed here, normalization forces X to be zero almost surely.

**Background on Gaussian convexity** · Joe Neeman, Grigoris Paouris · [An Interpolation Proof of Ehrhard’s Inequality](https://doi.org/10.1007/978-3-030-46762-3_12) · [Geometric Aspects of Functional Analysis, Lecture Notes in Mathematics 2266 (2020), 263–278](https://doi.org/10.1007/978-3-030-46762-3_12) · [Passage checked in arXiv 1605.07233v1](https://arxiv.org/pdf/1605.07233v1)

(1), p. 1, and §4, pp. 7–13, especially (13) · Locations in arXiv 1605.07233v1. The threshold in (8) and the approximation before (13) refer only to this preprint. The published chapter has not been compared.

The interpolation argument concerns the underlying Gaussian inequality. Here the law already satisfies the distributional assumption. The moment estimates use normalization at one and, for the last bounds, a finite exponential moment at two.

**Source status** · The preprint locations have been checked in the indicated versions. Published numbering is unconfirmed for those passages. At least one cited work is available here as a preprint with publication status unconfirmed.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Berger and coauthors · Chen · Liu and Xie · Fernández-Unzueta, Melbourne and Palafox-Castillo**. Convex functions of Gaussian vectors and Ehrhard’s inequality. 2610.31614v1, §§3.1–3.3 · Chen, Theorem 1, p. 195, and Theorem 2, part 1, (1), p. 196 · Liu and Xie, §§2–3 · Fernández-Unzueta, Melbourne and Palafox-Castillo, 2510.06676v1, for the distribution function comparison. Comparison from the recorded source review. Check the convention for point masses and the interval of finite exponential moments. For the centered bound on the negative half-line, Chen assumes square integrability of a convex function of a Gaussian vector. The remaining bounds use the library’s hypotheses on the law.

- Quentin Berger, Francesco Caravenna, Jeremy Clark, Alexander Dunlap, Yu Gu, Ziyang Liu, Shuta Nakajima, Rongfeng Sun, Li-Cheng Tsai, Zuodi Xie, Nikos Zygouras · [The Critical 2D KPZ Process](https://arxiv.org/pdf/2610.31614v1) · Preprint · publication unconfirmed as of 2026-12-26 · [arXiv 2610.31614v1](https://arxiv.org/pdf/2610.31614v1) · [Passage](https://arxiv.org/pdf/2610.31614v1#page=16)

- Wei-Kuo Chen · [A Gaussian convexity for logarithmic moment generating functions with applications in spin glasses](https://doi.org/10.1214/24-aihp1527) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 62(1) (2026), 195–206](https://doi.org/10.1214/24-aihp1527) · [arXiv 2311.08351v2](https://arxiv.org/pdf/2311.08351v2) · [Passage](https://doi.org/10.1214/24-aihp1527)

- Ziyang Liu, Zuodi Xie · [Moments Comparison Inequalities for Critical 2d Stochastic Heat Flow, Polymers and GMC](https://arxiv.org/pdf/2609.12820v1) · Preprint · publication unconfirmed as of 2026-12-26 · [arXiv 2609.12820v1](https://arxiv.org/pdf/2609.12820v1) · [Version 2](https://arxiv.org/pdf/2609.12820v2) · [Passage](https://arxiv.org/pdf/2609.12820v1#page=15)

- Maite Fernández-Unzueta, James Melbourne, Gerardo Palafox-Castillo · [On Convex Functions of Gaussian Variables](https://arxiv.org/pdf/2510.06676v1) · Preprint · publication unconfirmed as of 2026-12-26 · [arXiv 2510.06676v1](https://arxiv.org/pdf/2510.06676v1) · [Passage](https://arxiv.org/pdf/2510.06676v1)

## Proof idea

The negative exponential moments and the normalization at one give square integrability. Use the ratio in Definition 8.1, dividing the log moment generating function by its argument and taking the mean at zero. The ratio is convex and its slope at zero is half the variance. At one the ratio vanishes, so the tangent inequality bounds the variance. At a negative argument, multiplying the same inequality by the argument reverses it and gives the upper bound on the log moment generating function. When the exponential moment at two is finite, convexity at zero, one and two also bounds the negative mean, yielding the last estimate.

## Lean implementation

Scott Armstrong’s Critical2DKPZ implementation supplies the Gaussian convexity proofs. The library adapted imports and provided interfaces. The underlying notices and inherited credits remain applicable.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/weights.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.isEhrhardType_normalized_moment_bounds.json)
