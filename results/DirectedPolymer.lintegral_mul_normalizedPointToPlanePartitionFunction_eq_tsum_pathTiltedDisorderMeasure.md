# Theorem 19.4 · Pathwise representation of size bias

[Numbered index](../numbers.html#n19.4) · [DP, Theorem 19.4]

Reader’s guide · Changes of measure and negative free energy · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.PathTiltAndSingleCell.PathAverage
#check DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_eq_tsum_pathTiltedDisorderMeasure
```

[Dependency map](../maps/DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_eq_tsum_pathTiltedDisorderMeasure.html) · [Text](../maps/DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_eq_tsum_pathTiltedDisorderMeasure.md) · [Data](../maps/DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_eq_tsum_pathTiltedDisorderMeasure.json)

## Mathematical statement

**Assumptions**

Let P be any measure on the underlying space Ω. Assume that each disorder coordinate at times m < t ≤ n is measurable almost everywhere with respect to P. The reference law ν used to normalize the weights is a probability law with a finite exponential moment at β.

Let g be a nonnegative extended-real-valued function on Ω, measurable almost everywhere with respect to P. The integral of g times the normalized partition function with respect to P equals a sum over reference paths. Each term is the reference probability of the path times the integral of g under the measure tilted along that path.

## Comparison with the literature

**Related argument**

These steps separate a pathwise tilt, restriction to a block and control of the exceptional paths. A cell estimate must cover the specified starting sites.

[Compare by topic](../comparisons.html#n19.4)

## Setting and notation

- The density for a fixed path multiplies the normalized weights at its arrival sites. The increments have common reference law p.

## Scope

- The function g need not be determined by the disorder coordinates. No independence or common distribution is assumed for those coordinates. The tilted measures need not have total mass one.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.PathTiltAndSingleCell.PathAverage

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.PathTiltAndSingleCell.PathAverage
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem lintegral_mul_normalizedPointToPlanePartitionFunction_eq_tsum_pathTiltedDisorderMeasure : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω)
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
  (hMeas : ∀ j, m < j.1.val → j.1.val ≤ n → AEMeasurable (ω j) P)
  (g : Ω → ℝ≥0∞) (hg : AEMeasurable g P),
  (∫⁻ η, g η * normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) m n hmn x ∂P) =
    ∑' a : PathIncrements d (n - m), referencePathProbability p a *
      (∫⁻ η, g η ∂(pathTiltedDisorderMeasure ν β hExp P ω m n hmn x a))
)
```

## Related results

- [Theorem 19.5 · Restricting a path tilt to a finite block](../results/DirectedPolymer.lintegral_pathTiltedDisorderMeasure_eq_lintegral_block_tilt.md) · Changes of measure and negative free energy
- [Theorem 19.1 · Single-event criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell.md) · Changes of measure and negative free energy
- [Theorem 19.2 · For β ≥ 0, normalized free energy is negative exactly above the weak-disorder threshold](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md) · Changes of measure and negative free energy
- [Theorem 19.3 · Strong and very strong disorder for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md) · Changes of measure and negative free energy

## Cite this result

[DP, Theorem 19.4] · `\cite[Theorem~19.4]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 19.4 in the bibliography](../bibliography.html?q=19.4)

- [Stefan Junk, Hubert Lacoin · Proposition 3.1, Lemmas 3.2–3.3 and Proposition 4.1, pp. 95–97, and §4.3, pp. 99–100 (JL26a)](../bibliography.html#JL26a-sj)
- [Hubert Lacoin · (4.41), p. 488, and (4.42)–(4.45), p. 489 (Lac10)](../bibliography.html#Lac10-sj)

Compare coarse graining in Lacoin and size bias in Junk and Lacoin. The library separates the pathwise tilt from restriction to one block. The sufficient criterion requires a bound uniform over the specified starting sites.

**Tilt along a fixed path** · Hubert Lacoin · [New Bounds for the Free Energy of Directed Polymers in Dimension 1 + 1 and 1 + 2](https://doi.org/10.1007/s00220-009-0957-3) · [Communications in Mathematical Physics 294(2) (2010), 471–503](https://doi.org/10.1007/s00220-009-0957-3) · Published text · [arXiv 0901.0699v3](https://arxiv.org/pdf/0901.0699v3)

Published version · (4.41), p. 488, and (4.42)–(4.45), p. 489 · arXiv 0901.0699v3 · (4.41)–(4.45), pp. 17–18 · The relevant equation numbers agree. Page references differ.

For a fixed path the disorder density is the product of the normalized arrival weights. Average the integral under the tilted law over paths of the reference walk. The library gives this identity for any nonnegative measurable function and a countable path sum.

**Comparison** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

§§3.2–3.3, (19) and Lemma 3.3, pp. 96–97

Lemma 3.3 represents the size-biased environment by tilting the disorder along a sampled walk. The library first expands the weighted integral as a sum over paths. This identity for nonnegative integrands makes sense for any underlying measure with the stated measurability.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Lacoin · Junk and Lacoin**. Change of measure on a starting cell. Lacoin, (4.41)–(4.48), pp. 488–489 · Junk and Lacoin, Proposition 3.1 and Lemmas 3.2–3.3, pp. 95–97, Proposition 4.1, p. 97, and §4.3, pp. 99–100. Comparison from the recorded source review. The existence of one event for all starting sites in a cell is a hypothesis. No specific successful event is asserted.

- Hubert Lacoin · [New Bounds for the Free Energy of Directed Polymers in Dimension 1 + 1 and 1 + 2](https://doi.org/10.1007/s00220-009-0957-3) · [Communications in Mathematical Physics 294(2) (2010), 471–503](https://doi.org/10.1007/s00220-009-0957-3) · [arXiv 0901.0699v3](https://arxiv.org/pdf/0901.0699v3) · [Passage](https://doi.org/10.1007/s00220-009-0957-3)

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

## Proof idea

Write the normalized partition function as a sum over reference paths. Multiply by the given nonnegative function and use Tonelli’s theorem to integrate one path at a time. The product of normalized weights along each path is the density of its tilted measure. This change of measure uses no independence assumption and requires no normalization of the tilted measures.

## Lean implementation

The proof uses library results on product measures, tilts and fractional moments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/strong.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_eq_tsum_pathTiltedDisorderMeasure.json)
