# Theorem 15.13 · Moment bounds for partition functions averaged over starting sites in Gaussian disorder

[Numbered index](../numbers.html#n15.13) · [DP, Theorem 15.13]

Reader’s guide · Site weights, Gaussian disorder and concentration · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.GaussianPartitionFunction.P3
#check DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian
```

[Dependency map](../maps/DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian.html) · [Text](../maps/DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian.md) · [Data](../maps/DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian.json)

## Mathematical statement

**Assumptions**

The distribution of the initial site is fixed independently of the field. The mean of the Gaussian disorder is arbitrary and the variance may be zero.

For independent Gaussian disorder of any common mean and variance v ≥ 0, the average W over starting sites has mean one and log W has a law of Ehrhard type. The variance and negative moment bounds apply for every real β, with E[W²] ≤ exp((n − m)vβ²) for every walk and starting distribution.

## Comparison with the literature

**Different setting**

The library allows any starting probability distribution and any finite time interval, including one of length zero. For independent Gaussian disorder it proves the moment bounds uniformly over the walk and starting laws at fixed duration, variance and inverse temperature.

**Outstanding reference question**

- For works marked “publication unconfirmed”, the references identify the preprint versions used. The search on 28 December 2026 did not establish a published version.

[Compare by topic](../comparisons.html#n15.13)

## Setting and notation

- The independent site variables have a common Gaussian distribution. The parameter v is its variance.

## Scope

- The average over starting sites is taken before the logarithm.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.GaussianPartitionFunction.P3

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.GaussianPartitionFunction.P3
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedPointToPlanePartitionFunction_averaged_gaussian : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p π : PMF (LatticeSite d)) (μ : ℝ) (v : ℝ≥0) (β : ℝ)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P (gaussianReal μ v))
  (m n : ℕ) (hmn : m ≤ n),
  let W : Ω → ℝ≥0∞ := fun η =>
    ∑' x : LatticeSite d, π x * normalizedPointToPlanePartitionFunction p
      (gaussianReal μ v) β (integrable_exp_mul_gaussianReal β)
      (fun j => ω j η) m n hmn x
  let F : Ω → ℝ := fun η => Real.log (W η).toReal
  AEMeasurable W P ∧ (∀ᵐ η ∂P, 0 < W η ∧ W η < ⊤) ∧
  Integrable (fun η => (W η).toReal) P ∧ (∫ η, (W η).toReal ∂P) = 1 ∧
  IsEhrhardType (P.map F) ∧
  Integrable (fun η => (F η) ^ 2) P ∧
  Var[F; P] ≤ -2 * (∫ η, F η ∂P) ∧
  (∀ q : ℝ, 0 ≤ q →
    Integrable (fun η => (W η).toReal ^ (-q)) P ∧
    Real.log (∫ η, (W η).toReal ^ (-q) ∂P) ≤
      -q * (∫ η, F η ∂P) + q ^ 2 / 2 * Var[F; P]) ∧
  Integrable (fun η => (W η).toReal ^ 2) P ∧
  (∫ η, (W η).toReal ^ 2 ∂P) ≤ Real.exp (((n - m : ℕ) : ℝ) * (v : ℝ) * β ^ 2) ∧
  -2 * (∫ η, F η ∂P) ≤ Real.log (∫ η, (W η).toReal ^ 2 ∂P) ∧
  ∀ q : ℝ, 0 ≤ q → (∫ η, (W η).toReal ^ (-q) ∂P) ≤
    (∫ η, (W η).toReal ^ 2 ∂P) ^ (q * (q + 1) / 2)
)
```

## Related results

- [Theorem 15.12 · Moments of exponentially normalized laws of Ehrhard type](../results/DirectedPolymer.isEhrhardType_normalized_moment_bounds.md) · Site weights, Gaussian disorder and concentration
- [Theorem 13.20 · Exponential collision and overlap bounds for Gaussian disorder](../results/DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian.md) · Spatial covariance and meetings of two paths
- [Theorem 15.1 · Real moments of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_real_moment.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.2 · Derivative of normalized finite-volume free energy in Gaussian disorder](../results/DirectedPolymer.hasDerivAt_normalizedFiniteFreeEnergy_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.3 · Explicit exponential moment bound for the centered log partition function](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le_explicit.md) · Site weights, Gaussian disorder and concentration

## Cite this result

[DP, Theorem 15.13] · `\cite[Theorem~15.13]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 15.13 in the bibliography](../bibliography.html?q=15.13)

- [Quentin Berger and coauthors · (2.4)–(2.5), Lemma 3.2 and §§3.3–3.4 (BCC+26)](../bibliography.html#BCC+26-se)
- [Ziyang Liu, Zuodi Xie · Lemma 3.1 (LX26)](../bibliography.html#LX26-r5)

Liu and Xie consider finite sums with positive coefficients. The library also allows a countable average over starting sites, with the endpoint free. Finiteness of the first and second moments follows from the Gaussian model. No additional moment hypothesis on this average is needed.

**Comparison** · Ziyang Liu, Zuodi Xie · [Moments Comparison Inequalities for Critical 2d Stochastic Heat Flow, Polymers and GMC](https://arxiv.org/pdf/2609.12820v1) · Preprint · publication unconfirmed as of 2026-12-27 · [arXiv 2609.12820v1](https://arxiv.org/pdf/2609.12820v1) · [Version 2](https://arxiv.org/pdf/2609.12820v2)

Lemma 3.1, p. 17 in v1 and v2, and (3.1), p. 17 in v2

Version 1 treats dimension two and version 2 states the result in general dimension. The authors use simple symmetric walk and positive inverse temperature. A prescribed endpoint must be reachable to take the logarithm of its partition function. Formula (3.1) in version 2 omits the terminal weight. To match the last weighted arrival here, end their walk one step later and sum over its final site. The last unweighted transition then sums to one.

**Comparison** · Quentin Berger, Francesco Caravenna, Jeremy Clark, Alexander Dunlap, Yu Gu, Ziyang Liu, Shuta Nakajima, Rongfeng Sun, Li-Cheng Tsai, Zuodi Xie, Nikos Zygouras · [The Critical 2D KPZ Process](https://arxiv.org/pdf/2610.31614v1) · Preprint · publication unconfirmed as of 2026-12-27 · [arXiv 2610.31614v1](https://arxiv.org/pdf/2610.31614v1)

(2.4)–(2.5), Lemma 3.2 and §§3.3–3.4

The planar model supplies an example of averaging over initial sites. Here the walk, duration and distribution of the initial site are arbitrary under the stated assumptions.

**Source status** · At least one cited work is available here as a preprint with publication status unconfirmed.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Berger and coauthors · Liu and Xie**. Averaged partition functions in a Gaussian field. 2610.31614v1, (2.4)–(2.5), Lemma 3.2 and §§3.3–3.4 · Liu and Xie, Lemma 3.1. Comparison from the recorded source review. The countable starting distribution requires approximation. The statement also covers a degenerate Gaussian field.

- Quentin Berger, Francesco Caravenna, Jeremy Clark, Alexander Dunlap, Yu Gu, Ziyang Liu, Shuta Nakajima, Rongfeng Sun, Li-Cheng Tsai, Zuodi Xie, Nikos Zygouras · [The Critical 2D KPZ Process](https://arxiv.org/pdf/2610.31614v1) · Preprint · publication unconfirmed as of 2026-12-26 · [arXiv 2610.31614v1](https://arxiv.org/pdf/2610.31614v1) · [Passage](https://arxiv.org/pdf/2610.31614v1#page=16)

- Ziyang Liu, Zuodi Xie · [Moments Comparison Inequalities for Critical 2d Stochastic Heat Flow, Polymers and GMC](https://arxiv.org/pdf/2609.12820v1) · Preprint · publication unconfirmed as of 2026-12-26 · [arXiv 2609.12820v1](https://arxiv.org/pdf/2609.12820v1) · [Version 2](https://arxiv.org/pdf/2609.12820v2) · [Passage](https://arxiv.org/pdf/2609.12820v1)

## Proof idea

Expand the average over starting sites and paths. The mean is one because each normalized path weight has mean one. For finite sums the logarithm is a convex function of finitely many Gaussian coordinates. Pass to the countable sum using closure under weak convergence. For a fixed start two paths can meet at most once per step, giving the second moment bound. Jensen’s inequality preserves it under averaging over starts. Apply the moment bounds for laws of Ehrhard type.

## Lean implementation

Scott Armstrong’s log-sum-exp argument and Gaussian convexity formalization are used together with local approximation and collision estimates.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/weights.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian.json)
