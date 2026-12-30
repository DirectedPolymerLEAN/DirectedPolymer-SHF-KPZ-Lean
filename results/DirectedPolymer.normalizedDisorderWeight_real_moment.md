# Theorem 15.1 · Real moments of a normalized site weight

[Numbered index](../numbers.html#n15.1) · [DP, Theorem 15.1]

Reader’s guide · Site weights, Gaussian disorder and concentration · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.DisorderMoments.M13_1
#check DirectedPolymer.normalizedDisorderWeight_real_moment
```

[Dependency map](../maps/DirectedPolymer.normalizedDisorderWeight_real_moment.html) · [Text](../maps/DirectedPolymer.normalizedDisorderWeight_real_moment.md) · [Data](../maps/DirectedPolymer.normalizedDisorderWeight_real_moment.json)

## Mathematical statement

**Assumptions**

Use a probability law on the real line and the exponential integrability specified for each parameter.

For real h the moment of Y of order h is finite exactly when the exponential moment of the disorder at hβ is finite. In that case it equals this exponential moment divided by the h-th power of the exponential moment at β. For positive h the same finiteness condition characterizes the absolute moment of Y − 1 of order h.

## Comparison with the literature

**Deduction**

The exponential normalization gives the real moment formula under the indicated integrability assumptions.

[Compare by topic](../comparisons.html#n15.1)

## Setting and notation

- Here Y is the single-site exponential weight divided by its expectation. The parameter varies only when taking a limit or comparing temperatures.

## Scope

- These are statements about one disorder variable. They do not impose a moment assumption on the walk.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.DisorderMoments.M13_1

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.DisorderMoments.M13_1
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedDisorderWeight_real_moment : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν) (h : ℝ),
  let W := fun r => (normalizedDisorderWeight ν β hExp r).val
  let M := ∫⁻ r, (ENNReal.ofReal (W r)) ^ h ∂ν
  (M < ⊤ ↔ Integrable (fun r : ℝ => Real.exp ((h * β) * r)) ν) ∧
  (Integrable (fun r : ℝ => Real.exp ((h * β) * r)) ν →
    M = ENNReal.ofReal (Real.exp (cgf id ν (h * β) - h * cgf id ν β))) ∧
  (0 < h → (MemLp (fun r => W r - 1) (ENNReal.ofReal h) ν ↔ M < ⊤))
)
```

## Related results

- [Theorem 15.5 · Right derivative of the normalized weight at zero](../results/DirectedPolymer.normalizedDisorderWeight_sub_one_tendsto_Lp.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.6 · Site weight variance as inverse temperature tends to zero](../results/DirectedPolymer.normalizedDisorderWeightVariance_tendsto_div_sq.md) · Site weights, Gaussian disorder and concentration
- [Theorem 18.22 · Independence and moments of centered site weights](../results/DirectedPolymer.normalizedDisorderWeight_sub_one_independent_moments.md) · Polynomial chaos and the polymer expansion
- [Theorem 15.4 · Mixed centered moments at different inverse temperatures](../results/DirectedPolymer.normalizedDisorderWeight_mixed_centered_moment.md) · Site weights, Gaussian disorder and concentration
- [Definition 4.7 · Variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeightVariance.md) · Second moments and convergence
- [Theorem 15.2 · Derivative of normalized finite-volume free energy in Gaussian disorder](../results/DirectedPolymer.hasDerivAt_normalizedFiniteFreeEnergy_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.3 · Explicit exponential moment bound for the centered log partition function](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le_explicit.md) · Site weights, Gaussian disorder and concentration
- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · Paths and partition functions

## Cite this result

[DP, Theorem 15.1] · `\cite[Theorem~15.1]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 15.1 in the bibliography](../bibliography.html?q=15.1)

- [Francesco Caravenna, Francesca Cottini, Maurizia Rossi · Equations (1.1)–(1.2), (1.7) and (3.1)–(3.2) (CCR25)](../bibliography.html#CCR25-r1)

Compare the normalization of one weight in Caravenna, Cottini and Rossi. The limit of σ(β)² divided by β² as β decreases to zero includes infinite variance. The right derivative in Lᵖ has its own integrability assumption.

**Normalized site weights** · Francesco Caravenna, Francesca Cottini, Maurizia Rossi · [Quasi-critical fluctuations for 2D directed polymers](https://doi.org/10.1214/25-aap2182) · [The Annals of Applied Probability 35(4) (2025), 2604–2643](https://doi.org/10.1214/25-aap2182) · Published text · [arXiv 2307.02453v3](https://arxiv.org/pdf/2307.02453v3)

Published version · (1.1)–(1.2), p. 2604, (1.7), p. 2605, and (3.1)–(3.2), p. 2612 · arXiv 2307.02453v3 · (1.1)–(1.2), p. 1, (1.7), p. 2, and (3.1)–(3.2), p. 10 · The equation numbers agree. The comparison uses the mean and variance in (3.2). It does not rely on the higher moment estimate in that display.

The paper centers the exponential weight and computes its variance. For any real power the library requires the exponential moment at the product of the order and the inverse temperature. This is a statement at a fixed parameter. It gives no uniform bound after division by a shrinking standard deviation.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Caravenna, Cottini and Rossi**. Single-site normalization in quasi-critical fluctuations. Caravenna, Cottini and Rossi, (1.2), p. 2604, (1.7), p. 2605, and (3.1)–(3.2), p. 2612. Comparison from the recorded source review. The paper gives the mean and variance of a centered weight. The library treats real orders and mixed temperatures. For the right derivative at zero in a specified Lᵖ space, the corresponding moment of the negative part is an explicit assumption. The comparison does not use the higher moment bound in (3.2).

- Francesco Caravenna, Francesca Cottini, Maurizia Rossi · [Quasi-critical fluctuations for 2D directed polymers](https://doi.org/10.1214/25-aap2182) · [The Annals of Applied Probability 35(4) (2025), 2604–2643](https://doi.org/10.1214/25-aap2182) · [arXiv 2307.02453v3](https://arxiv.org/pdf/2307.02453v3) · [Passage](https://doi.org/10.1214/25-aap2182)

## Proof idea

Raising the normalized weight to a real power rescales the parameter in the exponential and raises the normalizing constant to that power. For positive orders, adding or subtracting one preserves finiteness of the absolute moment by the elementary bound on a power of a sum.

## Lean implementation

The library extends its normalized weight calculations using Mathlib integration and moment generating functions.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/weights.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedDisorderWeight_real_moment.json)
