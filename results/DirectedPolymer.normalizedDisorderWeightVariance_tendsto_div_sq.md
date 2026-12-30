# Theorem 15.6 · Site weight variance as inverse temperature tends to zero

[Numbered index](../numbers.html#n15.6) · [DP, Theorem 15.6]

Reader’s guide · Site weights, Gaussian disorder and concentration · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.DisorderMoments.M13_4
#check DirectedPolymer.normalizedDisorderWeightVariance_tendsto_div_sq
```

[Dependency map](../maps/DirectedPolymer.normalizedDisorderWeightVariance_tendsto_div_sq.html) · [Text](../maps/DirectedPolymer.normalizedDisorderWeightVariance_tendsto_div_sq.md) · [Data](../maps/DirectedPolymer.normalizedDisorderWeightVariance_tendsto_div_sq.json)

## Mathematical statement

**Assumptions**

Use a probability law on the real line and the exponential integrability specified for each parameter.

A positive inverse temperature is admissible if the exponential moment of the disorder at that parameter is finite. As admissible parameters approach zero from above, the variance of the normalized site weight, denoted by σ(β)², is eventually finite and tends to zero. The ratio σ(β)²/β² tends to the variance of the disorder if its second moment is finite and to infinity otherwise.

## Comparison with the literature

**Different setting**

Caravenna, Cottini and Rossi give the limit one for centered disorder of unit variance. Here the ratio tends to the disorder variance when finite and diverges for infinite second moment.

[Caravenna, Cottini and Rossi (2025) · discussion after (1.7)](https://doi.org/10.1214/25-aap2182)

Caravenna, Cottini and Rossi obtain limit one for centered disorder of unit variance. As the positive parameter approaches zero through admissible values, the ratio here tends to the variance for square-integrable disorder. It tends to infinity if the second moment is infinite.

[Compare by topic](../comparisons.html#n15.6)

## Setting and notation

- Here Y is the single-site exponential weight divided by its expectation. The parameter varies only when taking a limit or comparing temperatures.

## Scope

- These are statements about one disorder variable. They do not impose a moment assumption on the walk.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.DisorderMoments.M13_4

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.DisorderMoments.M13_4
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedDisorderWeightVariance_tendsto_div_sq : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  {ι : Type v} {l : Filter ι} (β : ι → ℝ) (hβ : Tendsto β l (𝓝[>] (0 : ℝ)))
  (hExp : ∀ i, Integrable (fun r : ℝ => Real.exp (β i * r)) ν),
  let σSq := fun i => normalizedDisorderWeightVariance ν (β i) (hExp i)
  (∀ᶠ i in l, σSq i < ⊤) ∧
  Tendsto σSq l (𝓝 0) ∧
  (MemLp id 2 ν → Tendsto (fun i => (σSq i).toReal / β i ^ 2) l (𝓝 (Var[id; ν]))) ∧
  (¬ MemLp id 2 ν → Tendsto (fun i => (σSq i).toReal / β i ^ 2) l atTop)
)
```

## Related results

- [Theorem 15.5 · Right derivative of the normalized weight at zero](../results/DirectedPolymer.normalizedDisorderWeight_sub_one_tendsto_Lp.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.1 · Real moments of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_real_moment.md) · Site weights, Gaussian disorder and concentration
- [Theorem 18.22 · Independence and moments of centered site weights](../results/DirectedPolymer.normalizedDisorderWeight_sub_one_independent_moments.md) · Polynomial chaos and the polymer expansion
- [Definition 4.7 · Variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeightVariance.md) · Second moments and convergence
- [Theorem 15.2 · Derivative of normalized finite-volume free energy in Gaussian disorder](../results/DirectedPolymer.hasDerivAt_normalizedFiniteFreeEnergy_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.3 · Explicit exponential moment bound for the centered log partition function](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le_explicit.md) · Site weights, Gaussian disorder and concentration
- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · Paths and partition functions

## Cite this result

[DP, Theorem 15.6] · `\cite[Theorem~15.6]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

### Citing the comparison

For the small-parameter variance asymptotic, including divergence of the ratio when the disorder has infinite second moment, see [DP, Theorem 15.6]. Compare the unit-variance case in Caravenna, Cottini and Rossi (2025, discussion after (1.7)).

~~~tex
For the small-parameter variance asymptotic, including divergence of the ratio when the disorder has infinite second moment, see~\cite[Theorem~15.6]{DirectedPolymer010}. Compare the unit-variance case in Caravenna, Cottini and Rossi~\cite[discussion after (1.7)]{CaravennaCottiniRossi2025}.
~~~

[Paper and library BibTeX](../citations/theorem-15.6.bib)

## Mathematical sources

[Find Theorem 15.6 in the bibliography](../bibliography.html?q=15.6)

- [Francesco Caravenna, Francesca Cottini, Maurizia Rossi · Equations (1.1)–(1.2), (1.7) and (3.1)–(3.2) (CCR25)](../bibliography.html#CCR25-r1)

Compare the normalization of one weight in Caravenna, Cottini and Rossi. The limit of σ(β)² divided by β² as β decreases to zero includes infinite variance. The right derivative in Lᵖ has its own integrability assumption.

**Normalized site weights** · Francesco Caravenna, Francesca Cottini, Maurizia Rossi · [Quasi-critical fluctuations for 2D directed polymers](https://doi.org/10.1214/25-aap2182) · [The Annals of Applied Probability 35(4) (2025), 2604–2643](https://doi.org/10.1214/25-aap2182) · Published text · [arXiv 2307.02453v3](https://arxiv.org/pdf/2307.02453v3)

Published version · (1.1)–(1.2), p. 2604, (1.7), p. 2605, and (3.1)–(3.2), p. 2612 · arXiv 2307.02453v3 · (1.1)–(1.2), p. 1, (1.7), p. 2, and (3.1)–(3.2), p. 10 · The equation numbers agree. The comparison uses the mean and variance in (3.2). It does not rely on the higher moment estimate in that display.

For centered unit-variance disorder the asymptotic after (1.7) gives limit one after division of the site variance by the squared inverse temperature. The library recovers the disorder variance in the finite case and proves divergence of the ratio in the infinite case, along admissible positive parameters.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Caravenna, Cottini and Rossi**. Single-site normalization in quasi-critical fluctuations. Caravenna, Cottini and Rossi, (1.2), p. 2604, (1.7), p. 2605, and (3.1)–(3.2), p. 2612. Comparison from the recorded source review. The paper gives the mean and variance of a centered weight. The library treats real orders and mixed temperatures. For the right derivative at zero in a specified Lᵖ space, the corresponding moment of the negative part is an explicit assumption. The comparison does not use the higher moment bound in (3.2).

- Francesco Caravenna, Francesca Cottini, Maurizia Rossi · [Quasi-critical fluctuations for 2D directed polymers](https://doi.org/10.1214/25-aap2182) · [The Annals of Applied Probability 35(4) (2025), 2604–2643](https://doi.org/10.1214/25-aap2182) · [arXiv 2307.02453v3](https://arxiv.org/pdf/2307.02453v3) · [Passage](https://doi.org/10.1214/25-aap2182)

## Proof idea

As the parameter decreases to zero, the exponential moments at that parameter and at twice its value tend to one. Thus the normalized weight variance tends to zero. Dividing by the squared parameter gives the variance of the exponential difference quotient divided by the square of the normalizing moment. For square-integrable disorder the quotient converges in mean square. Otherwise Fatou’s lemma gives divergence of its second moment. Dividing the quotient by its root mean square gives variables with second moment one that tend pointwise to zero. Their means tend to zero, so centering does not prevent divergence of the variance.

## Lean implementation

The library extends its normalized weight calculations using Mathlib integration and moment generating functions.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/weights.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedDisorderWeightVariance_tendsto_div_sq.json)
