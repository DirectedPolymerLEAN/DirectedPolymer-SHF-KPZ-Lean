# Theorem 15.11 · Negative exponential moments of laws of Ehrhard type

[Numbered index](../numbers.html#n15.11) · [DP, Theorem 15.11]

Reader’s guide · Site weights, Gaussian disorder and concentration · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.GaussianConvexity.G4
#check DirectedPolymer.integrable_exp_mul_of_isEhrhardType
```

[Dependency map](../maps/DirectedPolymer.integrable_exp_mul_of_isEhrhardType.html) · [Text](../maps/DirectedPolymer.integrable_exp_mul_of_isEhrhardType.md) · [Data](../maps/DirectedPolymer.integrable_exp_mul_of_isEhrhardType.json)

## Mathematical statement

**Assumptions**

Use a probability measure on the real line. For a limit use weak convergence to a probability law. For a moment bound impose the Ehrhard property and the normalization in the statement.

If X has a law of Ehrhard type, E[exp(qX)] is finite for every q ≤ 0.

## Comparison with the literature

**Deduction**

A supporting affine function gives all negative exponential moments. A point mass satisfies the conclusion directly, and the exponential moment at zero is one.

**Outstanding reference question**

- For works marked “publication unconfirmed”, the references identify the preprint versions used. The search on 28 December 2026 did not establish a published version.

[Compare by topic](../comparisons.html#n15.11)

## Setting and notation

- A law of Ehrhard type is described by its distribution function relative to the standard normal distribution, with point masses allowed.

## Scope

- Check the moment normalization separately. These results concern the law of a real variable and do not require a polymer.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.GaussianConvexity.G4

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.GaussianConvexity.G4
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem integrable_exp_mul_of_isEhrhardType : (
∀ {ν : Measure ℝ}, IsEhrhardType ν →
  ∀ {q : ℝ}, q ≤ 0 → Integrable (fun x => Real.exp (q * x)) ν
)
```

## Related results

- [Theorem 15.10 · Weak limits of laws of Ehrhard type](../results/DirectedPolymer.isEhrhardType_of_tendsto.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.12 · Moments of exponentially normalized laws of Ehrhard type](../results/DirectedPolymer.isEhrhardType_normalized_moment_bounds.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.1 · Real moments of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_real_moment.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.2 · Derivative of normalized finite-volume free energy in Gaussian disorder](../results/DirectedPolymer.hasDerivAt_normalizedFiniteFreeEnergy_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.3 · Explicit exponential moment bound for the centered log partition function](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le_explicit.md) · Site weights, Gaussian disorder and concentration

## Cite this result

[DP, Theorem 15.11] · `\cite[Theorem~15.11]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 15.11 in the bibliography](../bibliography.html?q=15.11)

- [Quentin Berger and coauthors · Definition 3.5 and Lemma 3.6 (BCC+26)](../bibliography.html#BCC+26-r3)
- [Ziyang Liu, Zuodi Xie · Definition 2.4 and Lemma 2.5 (LX26)](../bibliography.html#LX26-r2)

A supporting affine function bounds the convex function below. Integrating the exponential of this affine bound against the Gaussian law gives all negative exponential moments. At zero the moment equals one.

**Comparison** · Ziyang Liu, Zuodi Xie · [Moments Comparison Inequalities for Critical 2d Stochastic Heat Flow, Polymers and GMC](https://arxiv.org/pdf/2609.12820v1) · Preprint · publication unconfirmed as of 2026-12-27 · [arXiv 2609.12820v1](https://arxiv.org/pdf/2609.12820v1) · [Version 2](https://arxiv.org/pdf/2609.12820v2)

Lemma 2.5, pp. 12–14 in v1 and pp. 13–15 in v2

The lemma treats negative orders in their class. At order zero the integral equals one. For a constant variable the exponential moment is finite at every real parameter.

**Comparison** · Quentin Berger, Francesco Caravenna, Jeremy Clark, Alexander Dunlap, Yu Gu, Ziyang Liu, Shuta Nakajima, Rongfeng Sun, Li-Cheng Tsai, Zuodi Xie, Nikos Zygouras · [The Critical 2D KPZ Process](https://arxiv.org/pdf/2610.31614v1) · Preprint · publication unconfirmed as of 2026-12-27 · [arXiv 2610.31614v1](https://arxiv.org/pdf/2610.31614v1)

Definition 3.5 and Lemma 3.6, p. 18

The nondecreasing convex representation includes constants. A supporting affine function gives the required lower bound.

**Source status** · At least one cited work is available here as a preprint with publication status unconfirmed.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Berger and coauthors · Chen · Liu and Xie · Fernández-Unzueta, Melbourne and Palafox-Castillo**. Convex functions of Gaussian vectors and Ehrhard’s inequality. 2610.31614v1, §§3.1–3.3 · Chen, Theorem 1, p. 195, and Theorem 2, part 1, (1), p. 196 · Liu and Xie, §§2–3 · Fernández-Unzueta, Melbourne and Palafox-Castillo, 2510.06676v1, for the distribution function comparison. Comparison from the recorded source review. Check the convention for point masses and the interval of finite exponential moments. For the centered bound on the negative half-line, Chen assumes square integrability of a convex function of a Gaussian vector. The remaining bounds use the library’s hypotheses on the law.

- Quentin Berger, Francesco Caravenna, Jeremy Clark, Alexander Dunlap, Yu Gu, Ziyang Liu, Shuta Nakajima, Rongfeng Sun, Li-Cheng Tsai, Zuodi Xie, Nikos Zygouras · [The Critical 2D KPZ Process](https://arxiv.org/pdf/2610.31614v1) · Preprint · publication unconfirmed as of 2026-12-26 · [arXiv 2610.31614v1](https://arxiv.org/pdf/2610.31614v1) · [Passage](https://arxiv.org/pdf/2610.31614v1#page=16)

- Wei-Kuo Chen · [A Gaussian convexity for logarithmic moment generating functions with applications in spin glasses](https://doi.org/10.1214/24-aihp1527) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 62(1) (2026), 195–206](https://doi.org/10.1214/24-aihp1527) · [arXiv 2311.08351v2](https://arxiv.org/pdf/2311.08351v2) · [Passage](https://doi.org/10.1214/24-aihp1527)

- Ziyang Liu, Zuodi Xie · [Moments Comparison Inequalities for Critical 2d Stochastic Heat Flow, Polymers and GMC](https://arxiv.org/pdf/2609.12820v1) · Preprint · publication unconfirmed as of 2026-12-26 · [arXiv 2609.12820v1](https://arxiv.org/pdf/2609.12820v1) · [Version 2](https://arxiv.org/pdf/2609.12820v2) · [Passage](https://arxiv.org/pdf/2609.12820v1#page=15)

- Maite Fernández-Unzueta, James Melbourne, Gerardo Palafox-Castillo · [On Convex Functions of Gaussian Variables](https://arxiv.org/pdf/2510.06676v1) · Preprint · publication unconfirmed as of 2026-12-26 · [arXiv 2510.06676v1](https://arxiv.org/pdf/2510.06676v1) · [Passage](https://arxiv.org/pdf/2510.06676v1)

## Proof idea

Write the variable as a convex function of a standard normal variable. Bound the function below by an affine function. Multiplying by a nonpositive parameter gives an upper bound, whose exponential has finite Gaussian mean.

## Lean implementation

Scott Armstrong’s Critical2DKPZ implementation supplies the Gaussian convexity proofs. The library adapted imports and provided interfaces. The underlying notices and inherited credits remain applicable.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/weights.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.integrable_exp_mul_of_isEhrhardType.json)
