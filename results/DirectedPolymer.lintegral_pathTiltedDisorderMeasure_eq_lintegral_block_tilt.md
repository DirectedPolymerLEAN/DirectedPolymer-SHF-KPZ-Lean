# Theorem 19.5 · Restricting a path tilt to a finite block

[Numbered index](../numbers.html#n19.5) · [DP, Theorem 19.5]

Reader’s guide · Changes of measure and negative free energy · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.PathTiltAndSingleCell.BlockRestriction
#check DirectedPolymer.lintegral_pathTiltedDisorderMeasure_eq_lintegral_block_tilt
```

[Dependency map](../maps/DirectedPolymer.lintegral_pathTiltedDisorderMeasure_eq_lintegral_block_tilt.html) · [Text](../maps/DirectedPolymer.lintegral_pathTiltedDisorderMeasure_eq_lintegral_block_tilt.md) · [Data](../maps/DirectedPolymer.lintegral_pathTiltedDisorderMeasure_eq_lintegral_block_tilt.json)

## Mathematical statement

**Assumptions**

Use independent coordinates of common law ν, admissible β, and a nonnegative measurable function of the disorder in the specified finite block.

For any nonnegative measurable function of finitely many disorder coordinates, its integral under the full path tilt equals its integral under the tilt on the observed arrivals alone.

## Comparison with the literature

**Related argument**

These steps separate a pathwise tilt, restriction to a block and control of the exceptional paths. A cell estimate must cover the specified starting sites.

[Compare by topic](../comparisons.html#n19.5)

## Setting and notation

- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- The tilted sites are the arrivals along the path. The bias for a free endpoint averages over the walk.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.PathTiltAndSingleCell.BlockRestriction

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.PathTiltAndSingleCell.BlockRestriction
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem lintegral_pathTiltedDisorderMeasure_eq_lintegral_block_tilt : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
  (a : PathIncrements d (n - m)) (B : Finset (ℕ+ × LatticeSite d))
  (g : (↥B → ℝ) → ℝ≥0∞) (hg : Measurable g),
  let X := fun η (j : ↥B) => ω j.val η
  let Pblock := P.withDensity (fun η => ENNReal.ofReal
    (finiteEnvironmentTiltDensity (fun _ : ↥B => ν)
      (Finset.univ.filter (fun j : ↥B => j.val ∈ spineSites m n hmn x a))
      (fun _ => β) (fun _ _ => hExp) (X η)))
  (∫⁻ η, g (X η) ∂(pathTiltedDisorderMeasure ν β hExp P ω m n hmn x a)) =
    ∫⁻ η, g (X η) ∂Pblock
)
```

## Related results

- [Theorem 19.4 · Pathwise representation of size bias](../results/DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_eq_tsum_pathTiltedDisorderMeasure.md) · Changes of measure and negative free energy
- [Theorem 19.6 · Separating good and exceptional paths under a tilt](../results/DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_le_of_good_paths.md) · Changes of measure and negative free energy
- [Theorem 19.1 · Single-event criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell.md) · Changes of measure and negative free energy
- [Theorem 19.2 · For β ≥ 0, normalized free energy is negative exactly above the weak-disorder threshold](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md) · Changes of measure and negative free energy
- [Theorem 19.3 · Strong and very strong disorder for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md) · Changes of measure and negative free energy

## Cite this result

[DP, Theorem 19.5] · `\cite[Theorem~19.5]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 19.5 in the bibliography](../bibliography.html?q=19.5)

- [Stefan Junk, Hubert Lacoin · Proposition 3.1, Lemmas 3.2–3.3 and Proposition 4.1, pp. 95–97, and §4.3, pp. 99–100 (JL26a)](../bibliography.html#JL26a-sj)
- [Hubert Lacoin · (4.41), p. 488, and (4.42)–(4.45), p. 489 (Lac10)](../bibliography.html#Lac10-sj)

Compare coarse graining in Lacoin and size bias in Junk and Lacoin. The library separates the pathwise tilt from restriction to one block. The sufficient criterion requires a bound uniform over the specified starting sites.

**Tilt along a fixed path** · Hubert Lacoin · [New Bounds for the Free Energy of Directed Polymers in Dimension 1 + 1 and 1 + 2](https://doi.org/10.1007/s00220-009-0957-3) · [Communications in Mathematical Physics 294(2) (2010), 471–503](https://doi.org/10.1007/s00220-009-0957-3) · Published text · [arXiv 0901.0699v3](https://arxiv.org/pdf/0901.0699v3)

Published version · (4.41), p. 488, and (4.42)–(4.45), p. 489 · arXiv 0901.0699v3 · (4.41)–(4.45), pp. 17–18 · The relevant equation numbers agree. Page references differ.

Under the tilted law, only arrivals inside the observed block affect a function of the disorder in that block. The library proves the integral identity for every nonnegative measurable function of the selected coordinates.

**Comparison** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

Equation (19) and Lemma 3.3, pp. 96–97

The random-path representation uses a tilted law on the arrivals. For a fixed path the library restricts the density to observed arrivals before integrating a nonnegative function.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Lacoin · Junk and Lacoin**. Change of measure on a starting cell. Lacoin, (4.41)–(4.48), pp. 488–489 · Junk and Lacoin, Proposition 3.1 and Lemmas 3.2–3.3, pp. 95–97, Proposition 4.1, p. 97, and §4.3, pp. 99–100. Comparison from the recorded source review. The existence of one event for all starting sites in a cell is a hypothesis. No specific successful event is asserted.

- Hubert Lacoin · [New Bounds for the Free Energy of Directed Polymers in Dimension 1 + 1 and 1 + 2](https://doi.org/10.1007/s00220-009-0957-3) · [Communications in Mathematical Physics 294(2) (2010), 471–503](https://doi.org/10.1007/s00220-009-0957-3) · [arXiv 0901.0699v3](https://arxiv.org/pdf/0901.0699v3) · [Passage](https://doi.org/10.1007/s00220-009-0957-3)

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

## Proof idea

The two tilts give the same joint law on the observed coordinates. Integrating the nonnegative function against this common law gives the same value even if the integral is infinite.

## Lean implementation

The proof uses library results on product measures, tilts and fractional moments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/strong.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.lintegral_pathTiltedDisorderMeasure_eq_lintegral_block_tilt.json)
