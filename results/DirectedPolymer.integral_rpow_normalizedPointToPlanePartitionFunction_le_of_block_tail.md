# Theorem 19.13 · Fractional moment bound from a block event

[Numbered index](../numbers.html#n19.13) · [DP, Theorem 19.13]

Reader’s guide · Changes of measure and negative free energy · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.ShortBlockTails.FractionalMomentBound
#check DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_block_tail
```

[Dependency map](../maps/DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_block_tail.html) · [Text](../maps/DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_block_tail.md) · [Data](../maps/DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_block_tail.json)

## Mathematical statement

**Assumptions**

Use the given walk law, an independent environment of common law ν and an admissible β. Fix the starting site unless the bound explicitly ranges over starts.

Fix a real number ρ, a level u > 0 and a finite set of sites Λ. Assume that the normalized partition function from the origin at time zero over s steps strictly exceeds u with probability at least u^(−1−ρ). Take k consecutive blocks of duration s starting at time m, with m + ks ≤ N for terminal time N. Let E be the event that the reference walk is outside Λ at some block start, with walk probability P(E). For 0 < θ < 1 the moment of order θ over the full interval is at most (k |Λ| / u)^(1−θ) + (P(E) + exp(−k u^(−ρ)))^θ.

## Comparison with the literature

**Deduction**

The block event controls a fractional moment. Passing to a free energy bound requires the additional iteration and the hypotheses in the free energy criterion.

[Compare by topic](../comparisons.html#n19.13)

## Setting and notation

- A logarithmic short-block bound asks for every sufficiently high level to be exceeded in some duration bounded by a constant times its logarithm, with the specified power lower bound on the probability.
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.
- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.

## Scope

- The block event uses strict exceedance. A moment bound at a single horizon does not by itself prove the short-block hypothesis.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.ShortBlockTails.FractionalMomentBound

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.ShortBlockTails.FractionalMomentBound
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem integral_rpow_normalizedPointToPlanePartitionFunction_le_of_block_tail : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
  (s k : ℕ) (hfit : m + k * s ≤ N) (Λ : Finset (LatticeSite d))
  (u : ℝ) (hu : 0 < u)
  (ρ : ℝ) (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1)
  (htail : Real.rpow u (-1 - ρ) ≤ P.real {η |
    ENNReal.ofReal u < normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 s (Nat.zero_le _) 0}),
  let walk := Measure.pi (fun _ : Fin (N - m) => p.toMeasure)
  let E := {a : PathIncrements d (N - m) | ∃ i : Fin k,
    pathPosition m N x a ⟨m + i.val * s, Nat.le_add_right _ _,
      by have := Nat.mul_le_mul_right s i.isLt.le; omega⟩ ∉ Λ}
  (∫ η, Real.rpow (normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) m N hmN x).toReal θ ∂P) ≤
    Real.rpow ((k : ℝ) * (Λ.card : ℝ) / u) (1 - θ) +
    Real.rpow (walk.real E + Real.exp (-(k : ℝ) * Real.rpow u (-ρ))) θ
)
```

## Related results

- [Theorem 19.12 · Probability of no block exceedance under size bias](../results/DirectedPolymer.sizeBiasedDisorderMeasure_compl_blockPartitionFunctionExceedanceEvent_le.md) · Changes of measure and negative free energy
- [Theorem 19.14 · Decay of fractional moments from a short-block tail bound](../results/DirectedPolymer.tendsto_mul_integral_rpow_of_logarithmic_short_block_tail.md) · Changes of measure and negative free energy
- [Theorem 19.1 · Single-event criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell.md) · Changes of measure and negative free energy
- [Theorem 19.2 · For β ≥ 0, normalized free energy is negative exactly above the weak-disorder threshold](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md) · Changes of measure and negative free energy
- [Theorem 19.3 · Strong and very strong disorder for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md) · Changes of measure and negative free energy

## Cite this result

[DP, Theorem 19.13] · `\cite[Theorem~19.13]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 19.13 in the bibliography](../bibliography.html?q=19.13)

- [Francis Comets, Vincent Vargas · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273 (CV06)](../bibliography.html#CV06-sa)
- [Stefan Junk, Hubert Lacoin · Proposition 4.1 (block event) and Proposition 4.2 (short-duration tail) (JL26a)](../bibliography.html#JL26a-r5)

Junk and Lacoin allow every starting time from zero through the last possible start in Proposition 4.1. Definition 7.13 uses equally spaced block starts and strict exceedance. The proof in §4.3 also uses equally spaced starts for the estimate under size bias.

**Comparison** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

Proposition 4.1, p. 97, (24), p. 98, and §4.3, pp. 99–100

The two probabilities for the block event enter Lemma 3.2 on p. 96. Here a strict exceedance is required, so equality counts as failure.

**Comparison** · Francis Comets, Vincent Vargas · [Majorizing multiplicative cascades for directed polymers in random media](https://alea.impa.br/articles/v2/02-11.pdf) · [ALEA, Latin American Journal of Probability and Mathematical Statistics 2 (2006), 267–277](https://alea.impa.br/articles/v2/02-11.pdf) · [Article text](https://alea.impa.br/articles/v2/02-11.pdf#page=7) · [arXiv math/0510525v1](https://arxiv.org/pdf/math/0510525v1)

Published version · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273 · arXiv math/0510525v1 · (2.1)–(2.2), p. 3 and proof of Theorem 3.3, (3.4), pp. 7–8 · The line after (2.1) in arXiv v1, p. 3, reverses the starting site and endpoint of the walk. It gives the direction from x to 0. The journal, p. 270, defines Wₙ(x) for a walk from 0 to x, as required by (2.2) and used in the library. Both editions use (3.4) for the fractional moment inequality. The paper treats simple random walk. For a general step law, the countable sums also need justification.

The split sums over an intermediate site. The walk starts at the origin. Each step weights the arrival, including the last. For the fractional moment bound, split into independent time blocks and use subadditivity of the power between zero and one.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Junk and Lacoin · Comets and Vargas**. Block exceedances and fractional moments. Junk and Lacoin, Lemma 3.2, p. 96, Proposition 4.1, p. 97, and Proposition 4.2, (25)–(26), p. 98 · Comets and Vargas, proof of Theorem 3.3, (3.4), p. 273. Comparison from the recorded source review. Proposition 4.1 allows all block starts that fit and includes equality. The library uses equally spaced starts and strict exceedance. Proposition 4.2 concerns a duration from time zero. Equation (26) changes the measure at that duration.

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://doi.org/10.2140/om.2026.3.89)

- Francis Comets, Vincent Vargas · [Majorizing multiplicative cascades for directed polymers in random media](https://alea.impa.br/articles/v2/02-11.pdf) · [ALEA, Latin American Journal of Probability and Mathematical Statistics 2 (2006), 267–277](https://alea.impa.br/articles/v2/02-11.pdf) · [arXiv math/0510525v1](https://arxiv.org/pdf/math/0510525v1) · [Article text](https://alea.impa.br/articles/v2/02-11.pdf) · [Passage](https://alea.impa.br/articles/v2/02-11.pdf#page=7)

## Proof idea

Split the fractional moment over the grid exceedance event and its complement. Use the original probability bound on the event and the size-biased bound on its complement. The one-block tail assumption gives a lower bound for success under size bias, so the probability of repeated failure has the stated exponential bound.

## Lean implementation

The library uses its spine, walk displacement and finite-volume free energy estimates.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/strong.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_block_tail.json)
