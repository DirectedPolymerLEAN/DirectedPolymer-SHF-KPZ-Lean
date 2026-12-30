# Theorem 15.5 · Right derivative of the normalized weight at zero

[Numbered index](../numbers.html#n15.5) · [DP, Theorem 15.5]

Reader’s guide · Site weights, Gaussian disorder and concentration · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.DisorderMoments.M13_3
#check DirectedPolymer.normalizedDisorderWeight_sub_one_tendsto_Lp
```

[Dependency map](../maps/DirectedPolymer.normalizedDisorderWeight_sub_one_tendsto_Lp.html) · [Text](../maps/DirectedPolymer.normalizedDisorderWeight_sub_one_tendsto_Lp.md) · [Data](../maps/DirectedPolymer.normalizedDisorderWeight_sub_one_tendsto_Lp.json)

## Mathematical statement

**Assumptions**

Fix a real number h ≥ 1. Require a finite moment of that order of the negative part of the disorder. Approach zero from above through admissible inverse temperatures.

As β decreases to zero, the difference quotient (Y − 1)/β tends almost surely and in mean of order h to the disorder minus its mean. The logarithm of the exponential moment divided by β tends to that mean.

## Comparison with the literature

**Different hypotheses or conclusions**

The right derivative at zero uses the specified power moment on the negative tail and an exponential moment on the positive tail.

[Compare by topic](../comparisons.html#n15.5)

## Setting and notation

- Here Y is the single-site exponential weight divided by its expectation. The parameter varies only when taking a limit or comparing temperatures.

## Scope

- These are statements about one disorder variable. They do not impose a moment assumption on the walk.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.DisorderMoments.M13_3

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.DisorderMoments.M13_3
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedDisorderWeight_sub_one_tendsto_Lp : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (h : ℝ) (hh : 1 ≤ h) (ht : Integrable (fun r : ℝ => (max (-r) 0) ^ h) ν)
  {ι : Type v} {l : Filter ι} (β : ι → ℝ) (hβ : Tendsto β l (𝓝[>] (0 : ℝ)))
  (hExp : ∀ i, Integrable (fun r : ℝ => Real.exp (β i * r)) ν),
  let ξ := fun i r => (normalizedDisorderWeight ν (β i) (hExp i) r).val - 1
  let μ := ∫ r, r ∂ν
  (∀ᶠ i in l, MemLp (ξ i) (ENNReal.ofReal h) ν) ∧
  Tendsto (fun i => cgf id ν (β i) / β i) l (𝓝 μ) ∧
  (∀ᵐ r ∂ν, Tendsto (fun i => ξ i r / β i) l (𝓝 (r - μ))) ∧
  Tendsto (fun i => eLpNorm (fun r => ξ i r / β i - (r - μ))
    (ENNReal.ofReal h) ν) l (𝓝 0)
)
```

## Related results

- [Theorem 15.6 · Site weight variance as inverse temperature tends to zero](../results/DirectedPolymer.normalizedDisorderWeightVariance_tendsto_div_sq.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.1 · Real moments of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_real_moment.md) · Site weights, Gaussian disorder and concentration
- [Theorem 18.22 · Independence and moments of centered site weights](../results/DirectedPolymer.normalizedDisorderWeight_sub_one_independent_moments.md) · Polynomial chaos and the polymer expansion
- [Theorem 15.4 · Mixed centered moments at different inverse temperatures](../results/DirectedPolymer.normalizedDisorderWeight_mixed_centered_moment.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.2 · Derivative of normalized finite-volume free energy in Gaussian disorder](../results/DirectedPolymer.hasDerivAt_normalizedFiniteFreeEnergy_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.3 · Explicit exponential moment bound for the centered log partition function](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le_explicit.md) · Site weights, Gaussian disorder and concentration
- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · Paths and partition functions

## Cite this result

[DP, Theorem 15.5] · `\cite[Theorem~15.5]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 15.5 in the bibliography](../bibliography.html?q=15.5)

- [Francesco Caravenna, Francesca Cottini, Maurizia Rossi · Equations (1.1)–(1.2), (1.7) and (3.1)–(3.2) (CCR25)](../bibliography.html#CCR25-r1)
- [Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · (3.1), p. 19, and (6.7), p. 44 (CSZ17a)](../bibliography.html#CSZ17a-sa)

For a fixed order, the negative part of the disorder needs the corresponding power moment. A positive exponential moment controls the other tail for sufficiently small positive inverse temperatures. These estimates give the derivative from the right.

**Normalized site weights** · Francesco Caravenna, Francesca Cottini, Maurizia Rossi · [Quasi-critical fluctuations for 2D directed polymers](https://doi.org/10.1214/25-aap2182) · [The Annals of Applied Probability 35(4) (2025), 2604–2643](https://doi.org/10.1214/25-aap2182) · Published text · [arXiv 2307.02453v3](https://arxiv.org/pdf/2307.02453v3)

Published version · (1.1)–(1.2), p. 2604, (1.7), p. 2605, and (3.1)–(3.2), p. 2612 · arXiv 2307.02453v3 · (1.1)–(1.2), p. 1, (1.7), p. 2, and (3.1)–(3.2), p. 10 · The equation numbers agree. The comparison uses the mean and variance in (3.2). It does not rely on the higher moment estimate in that display.

The paper gives a variance asymptotic as the inverse temperature decreases to zero. For convergence of the difference quotient in a specified Lᵖ space, the library requires a moment of that order of the negative part. This matters as the inverse temperature decreases to zero from above.

**Earlier estimate for a single weight** · Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [Polynomial chaos and scaling limits of disordered systems](https://doi.org/10.4171/jems/660) · [Journal of the European Mathematical Society 19(1) (2017), 1–65](https://doi.org/10.4171/jems/660) · [Article text](https://ems.press/content/serial-article-files/32169#page=44)

(3.1), p. 19, and (6.7), p. 44

Caravenna, Cottini and Rossi cite this estimate in (3.2). The earlier argument controls even powers near zero using exponential moments on both sides of zero. Here the difference quotient converges from the right, with a separate negative-part moment at the chosen order.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Caravenna, Cottini and Rossi**. Single-site normalization in quasi-critical fluctuations. Caravenna, Cottini and Rossi, (1.2), p. 2604, (1.7), p. 2605, and (3.1)–(3.2), p. 2612. Comparison from the recorded source review. The paper gives the mean and variance of a centered weight. The library treats real orders and mixed temperatures. For the right derivative at zero in a specified Lᵖ space, the corresponding moment of the negative part is an explicit assumption. The comparison does not use the higher moment bound in (3.2).

- Francesco Caravenna, Francesca Cottini, Maurizia Rossi · [Quasi-critical fluctuations for 2D directed polymers](https://doi.org/10.1214/25-aap2182) · [The Annals of Applied Probability 35(4) (2025), 2604–2643](https://doi.org/10.1214/25-aap2182) · [arXiv 2307.02453v3](https://arxiv.org/pdf/2307.02453v3) · [Passage](https://doi.org/10.1214/25-aap2182)

## Proof idea

Bound the difference quotients on the positive tail by using a fixed positive exponential moment and on the negative tail by the assumed moment. Dominated convergence gives the right derivative of the normalizing moment and convergence in the stated mean. Differentiating the normalization subtracts the disorder mean.

## Lean implementation

The library extends its normalized weight calculations using Mathlib integration and moment generating functions.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/weights.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedDisorderWeight_sub_one_tendsto_Lp.json)
