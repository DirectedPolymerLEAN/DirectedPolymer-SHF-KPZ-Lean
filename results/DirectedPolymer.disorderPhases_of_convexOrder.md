# Theorem 11.3 · Transfer of disorder phases by convex order

[Numbered index](../numbers.html#n11.3) · [DP, Theorem 11.3]

Reader’s guide · Convex order and disorder phases · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.PolymerComparisons.B5
#check DirectedPolymer.disorderPhases_of_convexOrder
```

[Dependency map](../maps/DirectedPolymer.disorderPhases_of_convexOrder.html) · [Text](../maps/DirectedPolymer.disorderPhases_of_convexOrder.md) · [Data](../maps/DirectedPolymer.disorderPhases_of_convexOrder.json)

## Mathematical statement

**Assumptions**

Assume convex order for the normalized partition function laws at every duration.

For models ordered at every horizon, weak disorder transfers from the larger to the smaller law and strong disorder transfers in the other direction. The dimensions may differ.

## Comparison with the literature

**Deduction**

Uniform integrability passes from the larger law in convex order to the smaller law.

[Compare by topic](../comparisons.html#n11.3)

## Setting and notation

- A smaller law in convex order has smaller or equal expectation for every admissible convex function. The two means agree.
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- The two models may have different dimensions. Keep the direction of comparison when passing from laws to phases.
- Weak disorder transfers from the larger law to the smaller law. Strong disorder transfers in the reverse direction.
- This is a deduction from the comparison of convex functions.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.PolymerComparisons.B5

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.PolymerComparisons.B5
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem disorderPhases_of_convexOrder : (
∀ {d₁ d₂ : ℕ+} (p₁ : PMF (LatticeSite d₁)) (p₂ : PMF (LatticeSite d₂))
  (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
  (β₁ β₂ : ℝ)
  (hExp₁ : Integrable (fun r : ℝ => Real.exp (β₁ * r)) ν₁)
  (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν₂)
  (h : ∀ N : ℕ, ConvexOrder (normalizedPointToPlanePartitionFunctionLaw p₁ ν₁ β₁ hExp₁ N)
    (normalizedPointToPlanePartitionFunctionLaw p₂ ν₂ β₂ hExp₂ N))
  {Ω₁ : Type u} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
  (ω₁ : (ℕ+ × LatticeSite d₁) → Ω₁ → ℝ)
  (hIndep₁ : iIndepFun ω₁ P₁) (hLaw₁ : ∀ j, IdentDistrib (ω₁ j) id P₁ ν₁)
  (x₁ : LatticeSite d₁)
  {Ω₂ : Type v} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
  (ω₂ : (ℕ+ × LatticeSite d₂) → Ω₂ → ℝ)
  (hIndep₂ : iIndepFun ω₂ P₂) (hLaw₂ : ∀ j, IdentDistrib (ω₂ j) id P₂ ν₂)
  (x₂ : LatticeSite d₂),
  (WeakDisorder p₂ ν₂ β₂ hExp₂ P₂ ω₂ x₂ → WeakDisorder p₁ ν₁ β₁ hExp₁ P₁ ω₁ x₁) ∧
  (StrongDisorder p₁ ν₁ β₁ hExp₁ P₁ ω₁ x₁ → StrongDisorder p₂ ν₂ β₂ hExp₂ P₂ ω₂ x₂)
)
```

## Related results

- [Theorem 11.2 · Convex order of normalized partition functions as inverse temperature varies](../results/DirectedPolymer.convexOrder_of_inverseTemperature_le.md) · Convex order and disorder phases
- [Theorem 11.12 · Convex order from normalized site weights to normalized partition functions](../results/DirectedPolymer.convexOrder_of_normalizedDisorderWeight.md) · Convex order and disorder phases
- [Theorem 11.13 · Convex order of normalized partition functions under convolution of step laws](../results/DirectedPolymer.convexOrder_of_convolution.md) · Convex order and disorder phases
- [Theorem 11.15 · Comparison of normalized free energies by convex order](../results/DirectedPolymer.normalizedFreeEnergy_le_of_convexOrder.md) · Convex order and disorder phases
- [Theorem 11.18 · Comparison of integrability exponents by convex order](../results/DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_convexOrder.md) · Convex order and disorder phases
- [Theorem 11.1 · Convex order by excess above a threshold](../results/DirectedPolymer.convexOrder_iff_integral_posPart_le.md) · Convex order and disorder phases

## Cite this result

[DP, Theorem 11.3] · `\cite[Theorem~11.3]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 11.3 in the bibliography](../bibliography.html?q=11.3)

- [Stefan Junk · §1.3, p. 1089, and Theorem 2.1, (8), p. 1091 (Jun22)](../bibliography.html#Jun22-sa)
- [Hubert Lacoin · Lemmas 5.1–5.2 (Lac26)](../bibliography.html#Lac26-r2)

The comparison is between two models at each duration. Uniform integrability passes from the larger law in convex order to the smaller one.

**Context for convex order** · Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · Published text · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1)

Published version · §1.3, p. 1089, and Theorem 2.1, (8), p. 1091 · arXiv 2105.03107v1 · §1.3, p. 2, and Theorem 2.1, (8), p. 4 · Neither passage states the two-model implication.

Junk discusses the uniform integrability criterion and compares a future ratio within a single model. Transferring weak disorder between two models instead uses convex order at every duration and uniform integrability. The models may have different dimensions.

**Comparison** · Hubert Lacoin · [The localization transition for the directed polymer in a random environment is smooth](https://doi.org/10.5802/pmihes.28) · [Publications Mathématiques de l’IHÉS, online first (2026), 1–27](https://doi.org/10.5802/pmihes.28) · [Article text](https://pmihes.centre-mersenne.org/item/10.5802/pmihes.28.pdf#page=16) · [arXiv 2505.13382v2](https://arxiv.org/pdf/2505.13382v2)

Published version · §5.2, (5.7)–(5.8), p. 15, and Lemmas 5.1–5.2, p. 16 · arXiv 2505.13382v2 · §5.2, (30)–(31) and Lemmas 5.1–5.2, pp. 16–17 · The equations were renumbered. The lemma numbers agree.

Lacoin compares integrable laws with the same mean by expectations of the excess above each threshold. Lemma 5.1 compares independent pairs for functions convex in each coordinate. Lemma 5.2 orders normalized site weights and finite partition functions as the nonnegative inverse temperature increases.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Lacoin · Junk (2020, 2022)**. Convex order and comparison of polymer laws. Lacoin, §5.2, (5.7)–(5.8), p. 15, and Lemmas 5.1–5.2, p. 16 · Junk (2020), Theorem 1 and Corollary 1, p. 99, and Corollary 2, p. 101 · Junk (2022), Theorem 1.1(i), p. 1089, and (8), p. 1091. Comparison from the recorded source review. Lacoin compares site weights. Junk compares walks by adding an independent walk. These are different ways to order partition functions. The criterion for an all-time maximum has separate hypotheses.

- Hubert Lacoin · [The localization transition for the directed polymer in a random environment is smooth](https://doi.org/10.5802/pmihes.28) · [Publications Mathématiques de l’IHÉS, online first (2026), 1–27](https://doi.org/10.5802/pmihes.28) · [arXiv 2505.13382v2](https://arxiv.org/pdf/2505.13382v2) · [Article text](https://pmihes.centre-mersenne.org/item/10.5802/pmihes.28.pdf) · [Passage](https://pmihes.centre-mersenne.org/item/10.5802/pmihes.28.pdf#page=16)

- Stefan Junk · [Comparison of partition functions in a space–time random environment](https://doi.org/10.1007/s10955-020-02566-4) · [Journal of Statistical Physics 181(1) (2020), 95–115](https://doi.org/10.1007/s10955-020-02566-4) · [arXiv 1811.03684v1](https://arxiv.org/pdf/1811.03684v1) · [Passage](https://doi.org/10.1007/s10955-020-02566-4)

- Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1) · [Passage](https://doi.org/10.1007/s00220-021-04259-9)

## Proof idea

Compare the expected partition functions truncated at one. Convex order reverses the comparison of these truncated means. If they tend to zero for the smaller law, they must also tend to zero for the larger law. This transfers strong disorder, and the phase dichotomy transfers weak disorder in the opposite direction.

## Lean implementation

The implementation combines Mathlib convexity with local partition function and conditional expectation arguments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/comparisons.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.disorderPhases_of_convexOrder.json)
