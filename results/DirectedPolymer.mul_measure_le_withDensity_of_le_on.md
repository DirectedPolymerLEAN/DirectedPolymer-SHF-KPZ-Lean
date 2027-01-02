# Theorem 19.9 · Lower bound on event mass under a change of measure

[Numbered index](../numbers.html#n19.9) · [DP, Theorem 19.9]

Reader’s guide · Changes of measure and negative free energy · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.ShortBlockTails.WeightedMeasureLowerBound
#check DirectedPolymer.mul_measure_le_withDensity_of_le_on
```

[Dependency map](../maps/DirectedPolymer.mul_measure_le_withDensity_of_le_on.html) · [Text](../maps/DirectedPolymer.mul_measure_le_withDensity_of_le_on.md) · [Data](../maps/DirectedPolymer.mul_measure_le_withDensity_of_le_on.json)

## Mathematical statement

**Assumptions**

Take any measure P, a measurable event, a nonnegative extended function W and a nonnegative extended lower bound u on the event.

If a nonnegative density is at least u throughout a measurable event, the mass of the event under the weighted measure is at least u times its original mass. Both measures can have infinite mass.

## Comparison with the literature

**Different hypotheses or conclusions**

A lower bound on the density gives a lower bound on the weighted mass of an event.

[Compare by topic](../comparisons.html#n19.9)

## Setting and notation

- The weighted measure is obtained by applying the density W to P.

## Scope

- The comparison uses the measure defined by the density construction. The formal statement has no measurability assumption on W.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.ShortBlockTails.WeightedMeasureLowerBound

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.ShortBlockTails.WeightedMeasureLowerBound
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem mul_measure_le_withDensity_of_le_on : (
∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
  (W : Ω → ℝ≥0∞) (A : Set Ω) (hA : MeasurableSet A) (u : ℝ≥0∞),
  (∀ η ∈ A, u ≤ W η) → u * P A ≤ (P.withDensity W) A
)
```

## Related results

- [Theorem 19.10 · Tail probabilities under size bias](../results/DirectedPolymer.mul_probability_lt_normalizedPointToPlanePartitionFunction_le_sizeBiasedDisorderMeasure.md) · Changes of measure and negative free energy
- [Theorem 19.1 · Single-event criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell.md) · Changes of measure and negative free energy
- [Theorem 19.2 · For β ≥ 0, normalized free energy is negative exactly above the weak-disorder threshold](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md) · Changes of measure and negative free energy
- [Theorem 19.3 · Strong and very strong disorder for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md) · Changes of measure and negative free energy

## Cite this result

[DP, Theorem 19.9] · `\cite[Theorem~19.9]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 19.9 in the bibliography](../bibliography.html?q=19.9)

- [Francis Comets, Vincent Vargas · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273 (CV06)](../bibliography.html#CV06-sa)
- [Stefan Junk, Hubert Lacoin · Proposition 4.2, (25)–(26), p. 98 (JL26a)](../bibliography.html#JL26a-sl)

In (26) the density is a normalized partition function. The inequality here holds for any nonnegative density bounded below on the event, even for measures of infinite mass.

**Comparison** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

Proposition 4.2, (25)–(26), p. 98

In (26) the normalized partition function is the density. Here the event is measurable and the nonnegative density is bounded below on that event. The statement requires no separate measurability assumption on the density.

**Comparison** · Francis Comets, Vincent Vargas · [Majorizing multiplicative cascades for directed polymers in random media](https://alea.impa.br/articles/v2/02-11.pdf) · [ALEA, Latin American Journal of Probability and Mathematical Statistics 2 (2006), 267–277](https://alea.impa.br/articles/v2/02-11.pdf) · [Article text](https://alea.impa.br/articles/v2/02-11.pdf#page=7) · [arXiv math/0510525v1](https://arxiv.org/pdf/math/0510525v1)

Published version · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273 · arXiv math/0510525v1 · (2.1)–(2.2), p. 3 and proof of Theorem 3.3, (3.4), pp. 7–8 · The line after (2.1) in arXiv v1, p. 3, reverses the starting site and endpoint of the walk. It gives the direction from x to 0. The journal, p. 270, defines Wₙ(x) for a walk from 0 to x, as required by (2.2) and used in the library. Both editions use (3.4) for the fractional moment inequality. The paper treats simple random walk. For a general step law, the countable sums also need justification.

The split sums over an intermediate site. The walk starts at the origin. Each step weights the arrival, including the last. For the fractional moment bound, split into independent time blocks and use subadditivity of the power between zero and one.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Junk and Lacoin · Comets and Vargas**. Block exceedances and fractional moments. Junk and Lacoin, Lemma 3.2, p. 96, Proposition 4.1, p. 97, and Proposition 4.2, (25)–(26), p. 98 · Comets and Vargas, proof of Theorem 3.3, (3.4), p. 273. Comparison from the recorded source review. Proposition 4.1 allows all block starts that fit and includes equality. The library uses equally spaced starts and strict exceedance. Proposition 4.2 concerns a duration from time zero. Equation (26) changes the measure at that duration.

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://doi.org/10.2140/om.2026.3.89)

- Francis Comets, Vincent Vargas · [Majorizing multiplicative cascades for directed polymers in random media](https://alea.impa.br/articles/v2/02-11.pdf) · [ALEA, Latin American Journal of Probability and Mathematical Statistics 2 (2006), 267–277](https://alea.impa.br/articles/v2/02-11.pdf) · [arXiv math/0510525v1](https://arxiv.org/pdf/math/0510525v1) · [Article text](https://alea.impa.br/articles/v2/02-11.pdf) · [Passage](https://alea.impa.br/articles/v2/02-11.pdf#page=7)

## Proof idea

Integrate the pointwise lower bound for the density over the event. The integral of the constant is the threshold times the original mass. Nonnegative integration allows infinite masses.

## Lean implementation

The library uses its spine, walk displacement and finite-volume free energy estimates.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/strong.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.mul_measure_le_withDensity_of_le_on.json)
