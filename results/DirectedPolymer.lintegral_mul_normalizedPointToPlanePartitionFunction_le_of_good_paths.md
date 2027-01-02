# Theorem 19.6 · Separating good and exceptional paths under a tilt

[Numbered index](../numbers.html#n19.6) · [DP, Theorem 19.6]

Reader’s guide · Changes of measure and negative free energy · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.PathTiltAndSingleCell.GoodPaths
#check DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_le_of_good_paths
```

[Dependency map](../maps/DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_le_of_good_paths.html) · [Text](../maps/DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_le_of_good_paths.md) · [Data](../maps/DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_le_of_good_paths.json)

## Mathematical statement

**Assumptions**

Use independent coordinates of common law ν and admissible β. The nonnegative function is almost everywhere measurable, with the stated almost sure upper bound and integral bound along every good path.

Suppose a nonnegative function is bounded almost surely by M and its integral under the tilt along every path in a set G is at most δ. Its integral against the normalized partition function is at most δ times the reference probability of G plus M times that of its complement.

## Comparison with the literature

**Related argument**

These steps separate a pathwise tilt, restriction to a block and control of the exceptional paths. A cell estimate must cover the specified starting sites.

[Compare by topic](../comparisons.html#n19.6)

## Setting and notation

- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- The tilted sites are the arrivals along the path. The bias for a free endpoint averages over the walk.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.PathTiltAndSingleCell.GoodPaths

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.PathTiltAndSingleCell.GoodPaths
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem lintegral_mul_normalizedPointToPlanePartitionFunction_le_of_good_paths : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
  (g : Ω → ℝ≥0∞) (hg : AEMeasurable g P)
  (G : Set (PathIncrements d (n - m))) (M δ : ℝ≥0∞)
  (hM : ∀ᵐ η ∂P, g η ≤ M)
  (hGood : ∀ a ∈ G,
    (∫⁻ η, g η ∂(pathTiltedDisorderMeasure ν β hExp P ω m n hmn x a)) ≤ δ),
  let μ := Measure.pi (fun _ : Fin (n - m) => p.toMeasure)
  (∫⁻ η, g η * normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) m n hmn x ∂P) ≤ δ * μ G + M * μ Gᶜ
)
```

## Related results

- [Theorem 19.5 · Restricting a path tilt to a finite block](../results/DirectedPolymer.lintegral_pathTiltedDisorderMeasure_eq_lintegral_block_tilt.md) · Changes of measure and negative free energy
- [Theorem 19.7 · Weighted criterion for negative free energy on one starting cell](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction_one_cell.md) · Changes of measure and negative free energy
- [Theorem 19.1 · Single-event criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell.md) · Changes of measure and negative free energy
- [Theorem 19.2 · For β ≥ 0, normalized free energy is negative exactly above the weak-disorder threshold](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md) · Changes of measure and negative free energy
- [Theorem 19.3 · Strong and very strong disorder for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md) · Changes of measure and negative free energy

## Cite this result

[DP, Theorem 19.6] · `\cite[Theorem~19.6]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 19.6 in the bibliography](../bibliography.html?q=19.6)

- [Stefan Junk, Hubert Lacoin · Proposition 3.1, Lemmas 3.2–3.3 and Proposition 4.1, pp. 95–97, and §4.3, pp. 99–100 (JL26a)](../bibliography.html#JL26a-sj)
- [Hubert Lacoin · Section 4, equations (4.36)–(4.49) (Lac10)](../bibliography.html#Lac10-r3)

Compare coarse graining in Lacoin and size bias in Junk and Lacoin. The library separates the pathwise tilt from restriction to one block. The sufficient criterion requires a bound uniform over the specified starting sites.

**Separating paths** · Hubert Lacoin · [New Bounds for the Free Energy of Directed Polymers in Dimension 1 + 1 and 1 + 2](https://doi.org/10.1007/s00220-009-0957-3) · [Communications in Mathematical Physics 294(2) (2010), 471–503](https://doi.org/10.1007/s00220-009-0957-3) · Published text · [arXiv 0901.0699v3](https://arxiv.org/pdf/0901.0699v3)

Published version · (4.48)–(4.49), p. 489, (4.50), p. 490, and (4.62)–(4.64), p. 491 · arXiv 0901.0699v3 · (4.48)–(4.50), p. 18, and (4.62)–(4.64), pp. 19–20 · For confinement through the block, use the maximum over times as in (4.50).

The library assumes a bound under each path tilt on a chosen set and a common bound outside it. It does not construct the set. Controlling the maximum displacement along the path is stronger than controlling only the final displacement.

**Comparison** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

Lemma 3.3, p. 97, and the two exceptional events in §4.3, p. 99

The paper separates paths that leave a spatial box from failure to find a large block along the path. Here one can choose any set of good paths. The bound averages the estimate on those paths and the global bound on the remaining paths with their respective walk probabilities.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Lacoin · Junk and Lacoin**. Change of measure on a starting cell. Lacoin, (4.41)–(4.48), pp. 488–489 · Junk and Lacoin, Proposition 3.1 and Lemmas 3.2–3.3, pp. 95–97, Proposition 4.1, p. 97, and §4.3, pp. 99–100. Comparison from the recorded source review. The existence of one event for all starting sites in a cell is a hypothesis. No specific successful event is asserted.

- Hubert Lacoin · [New Bounds for the Free Energy of Directed Polymers in Dimension 1 + 1 and 1 + 2](https://doi.org/10.1007/s00220-009-0957-3) · [Communications in Mathematical Physics 294(2) (2010), 471–503](https://doi.org/10.1007/s00220-009-0957-3) · [arXiv 0901.0699v3](https://arxiv.org/pdf/0901.0699v3) · [Passage](https://doi.org/10.1007/s00220-009-0957-3)

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

## Proof idea

Write the weighted integral as an average over reference paths of the integrals under their respective path tilts. Use the sharper estimate on the chosen set of paths and the almost sure bound on its complement, since each tilted measure is absolutely continuous.

## Lean implementation

The proof uses library results on product measures, tilts and fractional moments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/strong.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_le_of_good_paths.json)
