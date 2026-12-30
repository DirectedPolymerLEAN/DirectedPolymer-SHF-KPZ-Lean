# Theorem 15.10 · Weak limits of laws of Ehrhard type

[Numbered index](../numbers.html#n15.10) · [DP, Theorem 15.10]

Reader’s guide · Site weights, Gaussian disorder and concentration · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.GaussianConvexity.G3
#check DirectedPolymer.isEhrhardType_of_tendsto
```

[Dependency map](../maps/DirectedPolymer.isEhrhardType_of_tendsto.html) · [Text](../maps/DirectedPolymer.isEhrhardType_of_tendsto.md) · [Data](../maps/DirectedPolymer.isEhrhardType_of_tendsto.json)

## Mathematical statement

**Assumptions**

Use a probability measure on the real line. For a limit use weak convergence to a probability law. For a moment bound impose the Ehrhard property and the normalization in the statement.

If probability laws of Ehrhard type converge weakly to a probability law on the real line, the limit is also of Ehrhard type, even if it is a point mass.

## Comparison with the literature

**Corresponding formulation**

The weak closure statement permits a constant limit as in Berger and coauthors. A conclusion about moments needs further hypotheses.

**Outstanding reference question**

- For works marked “publication unconfirmed”, the references identify the preprint versions used. The search on 28 December 2026 did not establish a published version.

[Compare by topic](../comparisons.html#n15.10)

## Setting and notation

- A law of Ehrhard type is described by its distribution function relative to the standard normal distribution, with point masses allowed.

## Scope

- Check the moment normalization separately. These results concern the law of a real variable and do not require a polymer.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.GaussianConvexity.G3

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.GaussianConvexity.G3
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem isEhrhardType_of_tendsto : (
∀ (ν : ℕ → ProbabilityMeasure ℝ) (νlim : ProbabilityMeasure ℝ),
  Tendsto ν atTop (nhds νlim) →
  (∀ n, IsEhrhardType (ν n : Measure ℝ)) →
  IsEhrhardType (νlim : Measure ℝ)
)
```

## Related results

- [Theorem 15.9 · Gaussian representation of laws of Ehrhard type](../results/DirectedPolymer.isEhrhardType_iff_exists_monotone_convex.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.11 · Negative exponential moments of laws of Ehrhard type](../results/DirectedPolymer.integrable_exp_mul_of_isEhrhardType.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.1 · Real moments of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_real_moment.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.2 · Derivative of normalized finite-volume free energy in Gaussian disorder](../results/DirectedPolymer.hasDerivAt_normalizedFiniteFreeEnergy_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.3 · Explicit exponential moment bound for the centered log partition function](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le_explicit.md) · Site weights, Gaussian disorder and concentration

## Cite this result

[DP, Theorem 15.10] · `\cite[Theorem~15.10]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 15.10 in the bibliography](../bibliography.html?q=15.10)

- [Quentin Berger and coauthors · Definition 3.5 and Lemma 3.6 (BCC+26)](../bibliography.html#BCC+26-r3)
- [Ziyang Liu, Zuodi Xie · Lemma 2.6 (LX26)](../bibliography.html#LX26-r3)

Berger and coauthors include a constant limit. Liu and Xie assume a nonconstant limit in Lemma 2.6. Weak closure is a distributional assertion and gives no convergence of moments.

**Comparison** · Quentin Berger, Francesco Caravenna, Jeremy Clark, Alexander Dunlap, Yu Gu, Ziyang Liu, Shuta Nakajima, Rongfeng Sun, Li-Cheng Tsai, Zuodi Xie, Nikos Zygouras · [The Critical 2D KPZ Process](https://arxiv.org/pdf/2610.31614v1) · Preprint · publication unconfirmed as of 2026-12-27 · [arXiv 2610.31614v1](https://arxiv.org/pdf/2610.31614v1)

Definition 3.5 and Lemma 3.6, p. 18

Constants are explicitly included. The law is tested with strict sublevel sets.

**Comparison** · Ziyang Liu, Zuodi Xie · [Moments Comparison Inequalities for Critical 2d Stochastic Heat Flow, Polymers and GMC](https://arxiv.org/pdf/2609.12820v1) · Preprint · publication unconfirmed as of 2026-12-27 · [arXiv 2609.12820v1](https://arxiv.org/pdf/2609.12820v1) · [Version 2](https://arxiv.org/pdf/2609.12820v2)

Lemma 2.6, pp. 12–14 in v1 and pp. 13–15 in v2

The authors require a nonconstant limit. The library also allows the weak limit to be a point mass.

**Source status** · At least one cited work is available here as a preprint with publication status unconfirmed.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Berger and coauthors · Chen · Liu and Xie · Fernández-Unzueta, Melbourne and Palafox-Castillo**. Convex functions of Gaussian vectors and Ehrhard’s inequality. 2610.31614v1, §§3.1–3.3 · Chen, Theorem 1, p. 195, and Theorem 2, part 1, (1), p. 196 · Liu and Xie, §§2–3 · Fernández-Unzueta, Melbourne and Palafox-Castillo, 2510.06676v1, for the distribution function comparison. Comparison from the recorded source review. Check the convention for point masses and the interval of finite exponential moments. For the centered bound on the negative half-line, Chen assumes square integrability of a convex function of a Gaussian vector. The remaining bounds use the library’s hypotheses on the law.

- Quentin Berger, Francesco Caravenna, Jeremy Clark, Alexander Dunlap, Yu Gu, Ziyang Liu, Shuta Nakajima, Rongfeng Sun, Li-Cheng Tsai, Zuodi Xie, Nikos Zygouras · [The Critical 2D KPZ Process](https://arxiv.org/pdf/2610.31614v1) · Preprint · publication unconfirmed as of 2026-12-26 · [arXiv 2610.31614v1](https://arxiv.org/pdf/2610.31614v1) · [Passage](https://arxiv.org/pdf/2610.31614v1#page=16)

- Wei-Kuo Chen · [A Gaussian convexity for logarithmic moment generating functions with applications in spin glasses](https://doi.org/10.1214/24-aihp1527) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 62(1) (2026), 195–206](https://doi.org/10.1214/24-aihp1527) · [arXiv 2311.08351v2](https://arxiv.org/pdf/2311.08351v2) · [Passage](https://doi.org/10.1214/24-aihp1527)

- Ziyang Liu, Zuodi Xie · [Moments Comparison Inequalities for Critical 2d Stochastic Heat Flow, Polymers and GMC](https://arxiv.org/pdf/2609.12820v1) · Preprint · publication unconfirmed as of 2026-12-26 · [arXiv 2609.12820v1](https://arxiv.org/pdf/2609.12820v1) · [Version 2](https://arxiv.org/pdf/2609.12820v2) · [Passage](https://arxiv.org/pdf/2609.12820v1#page=15)

- Maite Fernández-Unzueta, James Melbourne, Gerardo Palafox-Castillo · [On Convex Functions of Gaussian Variables](https://arxiv.org/pdf/2510.06676v1) · Preprint · publication unconfirmed as of 2026-12-26 · [arXiv 2510.06676v1](https://arxiv.org/pdf/2510.06676v1) · [Passage](https://arxiv.org/pdf/2510.06676v1)

## Proof idea

Apply the generalized inverse distribution functions to standard normal probabilities. For two fixed arguments, increase the values of the limiting transform by a small positive amount. Weak convergence gives these upper bounds for the approximating transforms at slightly larger arguments. Apply convexity there and transfer the resulting upper bound to the limiting transform at the original convex combination. Let the increase tend to zero. This also covers a constant limiting transform.

## Lean implementation

Scott Armstrong’s Critical2DKPZ implementation supplies the Gaussian convexity proofs. The library adapted imports and provided interfaces. The underlying notices and inherited credits remain applicable.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/weights.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.isEhrhardType_of_tendsto.json)
