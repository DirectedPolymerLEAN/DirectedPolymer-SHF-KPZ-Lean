# Theorem 15.4 · Mixed centered moments at different inverse temperatures

[Numbered index](../numbers.html#n15.4) · [DP, Theorem 15.4]

Reader’s guide · Site weights, Gaussian disorder and concentration · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.DisorderMoments.M13_2
#check DirectedPolymer.normalizedDisorderWeight_mixed_centered_moment
```

[Dependency map](../maps/DirectedPolymer.normalizedDisorderWeight_mixed_centered_moment.html) · [Text](../maps/DirectedPolymer.normalizedDisorderWeight_mixed_centered_moment.md) · [Data](../maps/DirectedPolymer.normalizedDisorderWeight_mixed_centered_moment.json)

## Mathematical statement

**Assumptions**

Every subset sum of the finitely many inverse temperatures must have a finite exponential moment, including the full sum.

The product of the centered normalized weights at a single site is integrable. Its expectation is the alternating sum over subsets of the exponential moment at the sum of the selected temperatures divided by the product of their individual exponential moments. The sign is negative for an odd number of omitted indices.

## Comparison with the literature

**Deduction**

Expand the centered factors and sum over subsets. Different indices may carry the same inverse temperature. The exponential moment is required at each subset sum.

[Compare by topic](../comparisons.html#n15.4)

## Setting and notation

- Here Y is the single-site exponential weight divided by its expectation. The parameter varies only when taking a limit or comparing temperatures.

## Scope

- These are statements about one disorder variable. They do not impose a moment assumption on the walk.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.DisorderMoments.M13_2

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.DisorderMoments.M13_2
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedDisorderWeight_mixed_centered_moment : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  {ι : Type uι} (s : Finset ι) (β : ι → ℝ)
  (hs : ∀ A ∈ s.powerset, Integrable (fun r : ℝ => Real.exp ((∑ i ∈ A, β i) * r)) ν),
  let X := fun r : ℝ => ∏ i ∈ s, (Real.exp (β i * r - cgf id ν (β i)) - 1)
  Integrable X ν ∧ (∫ r, X r ∂ν) =
    ∑ A ∈ s.powerset, (-1 : ℝ) ^ (s.card - A.card) *
      Real.exp (cgf id ν (∑ i ∈ A, β i) - ∑ i ∈ A, cgf id ν (β i))
)
```

## Related results

- [Theorem 15.1 · Real moments of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_real_moment.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.5 · Right derivative of the normalized weight at zero](../results/DirectedPolymer.normalizedDisorderWeight_sub_one_tendsto_Lp.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.2 · Derivative of normalized finite-volume free energy in Gaussian disorder](../results/DirectedPolymer.hasDerivAt_normalizedFiniteFreeEnergy_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.3 · Explicit exponential moment bound for the centered log partition function](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le_explicit.md) · Site weights, Gaussian disorder and concentration

## Cite this result

[DP, Theorem 15.4] · `\cite[Theorem~15.4]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 15.4 in the bibliography](../bibliography.html?q=15.4)

- [Francesco Caravenna, Francesca Cottini, Maurizia Rossi · Equations (1.1)–(1.2), (1.7) and (3.1)–(3.2) (CCR25)](../bibliography.html#CCR25-r1)

Compare the normalization of one weight in Caravenna, Cottini and Rossi. The limit of σ(β)² divided by β² as β decreases to zero includes infinite variance. The right derivative in Lᵖ has its own integrability assumption.

**Normalized site weights** · Francesco Caravenna, Francesca Cottini, Maurizia Rossi · [Quasi-critical fluctuations for 2D directed polymers](https://doi.org/10.1214/25-aap2182) · [The Annals of Applied Probability 35(4) (2025), 2604–2643](https://doi.org/10.1214/25-aap2182) · Published text · [arXiv 2307.02453v3](https://arxiv.org/pdf/2307.02453v3)

Published version · (1.1)–(1.2), p. 2604, (1.7), p. 2605, and (3.1)–(3.2), p. 2612 · arXiv 2307.02453v3 · (1.1)–(1.2), p. 1, (1.7), p. 2, and (3.1)–(3.2), p. 10 · The equation numbers agree. The comparison uses the mean and variance in (3.2). It does not rely on the higher moment estimate in that display.

The paper uses one temperature. The library takes several weights built from the same disorder value and expands the product of their centered versions. Finiteness at every subset sum justifies the termwise integration.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Caravenna, Cottini and Rossi**. Single-site normalization in quasi-critical fluctuations. Caravenna, Cottini and Rossi, (1.2), p. 2604, (1.7), p. 2605, and (3.1)–(3.2), p. 2612. Comparison from the recorded source review. The paper gives the mean and variance of a centered weight. The library treats real orders and mixed temperatures. For the right derivative at zero in a specified Lᵖ space, the corresponding moment of the negative part is an explicit assumption. The comparison does not use the higher moment bound in (3.2).

- Francesco Caravenna, Francesca Cottini, Maurizia Rossi · [Quasi-critical fluctuations for 2D directed polymers](https://doi.org/10.1214/25-aap2182) · [The Annals of Applied Probability 35(4) (2025), 2604–2643](https://doi.org/10.1214/25-aap2182) · [arXiv 2307.02453v3](https://arxiv.org/pdf/2307.02453v3) · [Passage](https://doi.org/10.1214/25-aap2182)

## Proof idea

Expand each centered factor as the normalized weight minus one. For each subset of retained weights, combine the exponentials of the same disorder variable before taking expectation. Every omitted weight contributes a minus sign.

## Lean implementation

The library extends its normalized weight calculations using Mathlib integration and moment generating functions.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/weights.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedDisorderWeight_mixed_centered_moment.json)
