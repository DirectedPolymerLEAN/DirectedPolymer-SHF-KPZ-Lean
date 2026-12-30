# Theorem 19.10 · Tail probabilities under size bias

[Numbered index](../numbers.html#n19.10) · [DP, Theorem 19.10]

Reader’s guide · Changes of measure and negative free energy · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.ShortBlockTails.SizeBiasedTail
#check DirectedPolymer.mul_probability_lt_normalizedPointToPlanePartitionFunction_le_sizeBiasedDisorderMeasure
```

[Dependency map](../maps/DirectedPolymer.mul_probability_lt_normalizedPointToPlanePartitionFunction_le_sizeBiasedDisorderMeasure.html) · [Text](../maps/DirectedPolymer.mul_probability_lt_normalizedPointToPlanePartitionFunction_le_sizeBiasedDisorderMeasure.md) · [Data](../maps/DirectedPolymer.mul_probability_lt_normalizedPointToPlanePartitionFunction_le_sizeBiasedDisorderMeasure.json)

## Mathematical statement

**Assumptions**

Use the given walk law, an independent environment of common law ν and an admissible β. Fix the starting site unless the bound explicitly ranges over starts.

For any real u ≥ 0, the size-biased probability that the normalized partition function strictly exceeds u is at least u times its original probability, using the same start and duration for the bias and the event.

## Comparison with the literature

**Different hypotheses or conclusions**

The block comparison with Junk and Lacoin uses a different range of starting times. Here the complement of a strict exceedance includes equality.

[Compare by topic](../comparisons.html#n19.10)

## Setting and notation

- A logarithmic short-block bound asks for every sufficiently high level to be exceeded in some duration bounded by a constant times its logarithm, with the specified power lower bound on the probability.
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.
- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.

## Scope

- The block event uses strict exceedance. A moment bound at a single horizon does not by itself prove the short-block hypothesis.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.ShortBlockTails.SizeBiasedTail

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.ShortBlockTails.SizeBiasedTail
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem mul_probability_lt_normalizedPointToPlanePartitionFunction_le_sizeBiasedDisorderMeasure : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d) (u : ℝ) (hu : 0 ≤ u),
  let A := {η | ENNReal.ofReal u < normalizedPointToPlanePartitionFunction
    p ν β hExp (fun j => ω j η) m n hmn x}
  u * P.real A ≤ (sizeBiasedDisorderMeasure p ν β hExp P ω m n hmn x).real A
)
```

## Related results

- [Theorem 19.9 · Lower bound on event mass under a change of measure](../results/DirectedPolymer.mul_measure_le_withDensity_of_le_on.md) · Changes of measure and negative free energy
- [Theorem 19.11 · Union bound for a block exceedance](../results/DirectedPolymer.probability_blockPartitionFunctionExceedanceEvent_le.md) · Changes of measure and negative free energy
- [Theorem 19.1 · Single-event criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell.md) · Changes of measure and negative free energy
- [Theorem 19.2 · For β ≥ 0, normalized free energy is negative exactly above the weak-disorder threshold](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md) · Changes of measure and negative free energy
- [Theorem 19.3 · Strong and very strong disorder for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md) · Changes of measure and negative free energy

## Cite this result

[DP, Theorem 19.10] · `\cite[Theorem~19.10]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 19.10 in the bibliography](../bibliography.html?q=19.10)

- [Francis Comets, Vincent Vargas · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273 (CV06)](../bibliography.html#CV06-sa)
- [Stefan Junk, Hubert Lacoin · §§3–4, especially Proposition 4.2, (25)–(26), p. 98 (JL26a)](../bibliography.html#JL26a-sl)

Junk and Lacoin use a larger range of starting times and a non-strict threshold. Here equality is on the complementary side of the event. The fractional moment estimate and the negative free-energy implication have separate assumptions.

**Comparison** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

§§3–4, especially Proposition 4.2, (25)–(26), p. 98

Check the walk law, moment assumptions and strictness of the threshold in the indicated passage.

**Comparison** · Francis Comets, Vincent Vargas · [Majorizing multiplicative cascades for directed polymers in random media](https://alea.impa.br/articles/v2/02-11.pdf) · [ALEA, Latin American Journal of Probability and Mathematical Statistics 2 (2006), 267–277](https://alea.impa.br/articles/v2/02-11.pdf) · [Article text](https://alea.impa.br/articles/v2/02-11.pdf#page=7) · [arXiv math/0510525v1](https://arxiv.org/pdf/math/0510525v1)

Published version · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273 · arXiv math/0510525v1 · (2.1)–(2.2), p. 3 and proof of Theorem 3.3, (3.4), pp. 7–8 · Same numbered split and fractional moment inequality. The source uses simple random walk. Countable step laws require control of the sums.

The split sums over an intermediate site. The walk starts at the origin. Each step weights the arrival, including the last. For the fractional moment bound, split into independent time blocks and use subadditivity of the power between zero and one.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Junk and Lacoin · Comets and Vargas**. Block exceedances and fractional moments. Junk and Lacoin, §§3–4, especially Lemma 3.2 on p. 96 and Proposition 4.2 on p. 98 · Comets and Vargas, proof of Theorem 3.3, (3.4), p. 273. Comparison from the recorded source review. The comparison in the paper uses a larger collection of start times and includes equality. This guide uses the strict threshold of the library.

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://doi.org/10.2140/om.2026.3.89)

- Francis Comets, Vincent Vargas · [Majorizing multiplicative cascades for directed polymers in random media](https://alea.impa.br/articles/v2/02-11.pdf) · [ALEA, Latin American Journal of Probability and Mathematical Statistics 2 (2006), 267–277](https://alea.impa.br/articles/v2/02-11.pdf) · [arXiv math/0510525v1](https://arxiv.org/pdf/math/0510525v1) · [Article text](https://alea.impa.br/articles/v2/02-11.pdf) · [Passage](https://alea.impa.br/articles/v2/02-11.pdf#page=7)

## Proof idea

The normalized partition function is the density of the size-biased law. On the strict exceedance event it is at least the threshold. Apply the lower bound for the mass of an event under a density.

## Lean implementation

The library uses its spine, walk displacement and finite-volume free energy estimates.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/strong.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.mul_probability_lt_normalizedPointToPlanePartitionFunction_le_sizeBiasedDisorderMeasure.json)
