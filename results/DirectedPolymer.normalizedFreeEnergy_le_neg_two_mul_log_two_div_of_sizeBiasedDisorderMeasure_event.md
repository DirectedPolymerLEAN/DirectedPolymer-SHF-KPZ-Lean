# Theorem 19.8 · Single-event criterion at exponent one half for negative normalized free energy

[Numbered index](../numbers.html#n19.8) · [DP, Theorem 19.8]

Reader’s guide · Changes of measure and negative free energy · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.PathTiltAndSingleCell.HalfMomentCriterion
#check DirectedPolymer.normalizedFreeEnergy_le_neg_two_mul_log_two_div_of_sizeBiasedDisorderMeasure_event
```

[Dependency map](../maps/DirectedPolymer.normalizedFreeEnergy_le_neg_two_mul_log_two_div_of_sizeBiasedDisorderMeasure_event.html) · [Text](../maps/DirectedPolymer.normalizedFreeEnergy_le_neg_two_mul_log_two_div_of_sizeBiasedDisorderMeasure_event.md) · [Data](../maps/DirectedPolymer.normalizedFreeEnergy_le_neg_two_mul_log_two_div_of_sizeBiasedDisorderMeasure_event.json)

## Mathematical statement

**Assumptions**

Fix dimension d and a common bound c > 0 on the subgaussian parameter of each step coordinate itself, before any centering. Use integrable disorder, admissible β and a positive duration at most the square of the cell side length.

Assume integrable disorder at an admissible inverse temperature. The duration is positive and at most the square of the cell side length. For θ = 1/2 there is a threshold 0 < ε < 1 depending only on dimension and the common subgaussian parameter. Use one measurable event for the cell containing the origin. If its original probability and the size-biased probability of its complement for every start in this cell are at most ε, the normalized free energy is at most −2 log 2 divided by n.

## Comparison with the literature

**Specialization**

Take exponent one half in the single-event criterion, keeping the same event for every start in the cell.

[Compare by topic](../comparisons.html#n19.8)

## Setting and notation

- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- One choice must work over all starts in the specified cell. These implications do not construct an event or a weight.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.PathTiltAndSingleCell.HalfMomentCriterion

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.PathTiltAndSingleCell.HalfMomentCriterion
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedFreeEnergy_le_neg_two_mul_log_two_div_of_sizeBiasedDisorderMeasure_event : (
∀ (d : ℕ+) (c : ℝ≥0) (hc : 0 < c),
  ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
    ∀ (p : PMF (LatticeSite d))
      (hSub : ∀ b : Fin d.val,
        HasSubgaussianMGF (fun z : LatticeSite d => (z b : ℝ)) c p.toMeasure)
      (ν : Measure ℝ) [IsProbabilityMeasure ν]
      (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
      (hAbs : Integrable (fun r : ℝ => |r|) ν)
      (l n : ℕ+) (hn : n.val ≤ l.val ^ 2)
      (A : Set ((ℕ+ × LatticeSite d) → ℝ)) (hA : MeasurableSet A),
      let P := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
      P A ≤ ENNReal.ofReal ε →
      (∀ x ∈ coarseLatticeCell l 0,
        sizeBiasedDisorderMeasure p ν β hExp P (fun j η => η j)
          0 n.val (Nat.zero_le _) x Aᶜ ≤ ENNReal.ofReal ε) →
      normalizedFreeEnergy p ν β hExp hAbs ≤ -(2 * Real.log 2) / (n.val : ℝ) ∧
        normalizedFreeEnergy p ν β hExp hAbs < 0
)
```

## Related results

- [Theorem 19.1 · Single-event criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell.md) · Changes of measure and negative free energy
- [Theorem 19.2 · For β ≥ 0, normalized free energy is negative exactly above the weak-disorder threshold](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md) · Changes of measure and negative free energy
- [Theorem 19.3 · Strong and very strong disorder for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md) · Changes of measure and negative free energy

## Cite this result

[DP, Theorem 19.8] · `\cite[Theorem~19.8]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 19.8 in the bibliography](../bibliography.html?q=19.8)

- [Stefan Junk, Hubert Lacoin · Proposition 3.1, Lemmas 3.2–3.3 and Proposition 4.1, pp. 95–97, and §4.3, pp. 99–100 (JL26a)](../bibliography.html#JL26a-sj)
- [Hubert Lacoin · Section 4, equations (4.36)–(4.49) (Lac10)](../bibliography.html#Lac10-r3)

The same event must work for every start in a cell. This is a conditional deduction from the weighted criterion. It supplies no construction of the event. The exponent one half is a specialization.

**Single starting cell** · Hubert Lacoin · [New Bounds for the Free Energy of Directed Polymers in Dimension 1 + 1 and 1 + 2](https://doi.org/10.1007/s00220-009-0957-3) · [Communications in Mathematical Physics 294(2) (2010), 471–503](https://doi.org/10.1007/s00220-009-0957-3) · Published text · [arXiv 0901.0699v3](https://arxiv.org/pdf/0901.0699v3)

Published version · (4.36)–(4.41), p. 488, and (4.42)–(4.48), p. 489 · arXiv 0901.0699v3 · (4.36)–(4.48), pp. 17–18 · The relevant equation numbers agree. Page references differ.

This is the conditional event criterion at power one half. The same event must work for every starting site in the cell. The factor two comes from dividing the logarithmic bound by the fractional power.

**Comparison** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

Lemma 3.2, p. 96, and Proposition 4.1, p. 97

At exponent one half, Lemma 3.2 gives the sum of the square roots of two probabilities. The paper constructs an event for its model. Here one event must work for every starting site in the cell. Under the stated walk assumptions this gives the explicit negative bound on free energy.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Lacoin · Junk and Lacoin**. Change of measure on a starting cell. Lacoin, (4.41)–(4.48), pp. 488–489 · Junk and Lacoin, Proposition 3.1 and Lemmas 3.2–3.3, pp. 95–97, Proposition 4.1, p. 97, and §4.3, pp. 99–100. Comparison from the recorded source review. The existence of one event for all starting sites in a cell is a hypothesis. No specific successful event is asserted.

- Hubert Lacoin · [New Bounds for the Free Energy of Directed Polymers in Dimension 1 + 1 and 1 + 2](https://doi.org/10.1007/s00220-009-0957-3) · [Communications in Mathematical Physics 294(2) (2010), 471–503](https://doi.org/10.1007/s00220-009-0957-3) · [arXiv 0901.0699v3](https://arxiv.org/pdf/0901.0699v3) · [Passage](https://doi.org/10.1007/s00220-009-0957-3)

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

## Proof idea

Set the fractional moment order equal to one half in the event criterion for a single cell. The event still has to work for every starting site in the cell. Substituting this order gives the stated free energy bound.

## Lean implementation

The proof uses library results on product measures, tilts and fractional moments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/strong.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedFreeEnergy_le_neg_two_mul_log_two_div_of_sizeBiasedDisorderMeasure_event.json)
