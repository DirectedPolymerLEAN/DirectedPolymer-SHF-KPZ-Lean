# Theorem 19.7 · Weighted criterion for negative free energy on one starting cell

[Numbered index](../numbers.html#n19.7) · [DP, Theorem 19.7]

Reader’s guide · Changes of measure and negative free energy · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.PathTiltAndSingleCell.WeightedCriterion
#check DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction_one_cell
```

[Dependency map](../maps/DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction_one_cell.html) · [Text](../maps/DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction_one_cell.md) · [Data](../maps/DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction_one_cell.json)

## Mathematical statement

**Assumptions**

Fix dimension d and a common bound c > 0 on the subgaussian parameter of each step coordinate itself, before any centering. Fix 0 < θ < 1. Fix C > 0 as the bound on the negative moment of the auxiliary weight. Use integrable disorder, admissible β and a positive duration at most the square of the cell side length.

Assume integrable disorder at an admissible inverse temperature. The duration is positive and at most the square of the cell side length. There is a positive threshold depending only on the dimension, the subgaussian bound, θ and C. Take a single strictly positive measurable weight whose moment of order −θ/(1 − θ) is at most C. If the expected product of this weight and the normalized partition function is at most the threshold for every start in the cell containing the origin, the normalized free energy is at most log(1/2) divided by θn, hence strictly negative.

## Comparison with the literature

**Related argument**

These steps separate a pathwise tilt, restriction to a block and control of the exceptional paths. A cell estimate must cover the specified starting sites.

[Compare by topic](../comparisons.html#n19.7)

## Setting and notation

- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- One choice must work over all starts in the specified cell. These implications do not construct an event or a weight.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.PathTiltAndSingleCell.WeightedCriterion

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.PathTiltAndSingleCell.WeightedCriterion
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction_one_cell : (
∀ (d : ℕ+) (c : ℝ≥0) (hc : 0 < c) (θ C : ℝ)
  (hθ : 0 < θ) (hθ1 : θ < 1) (hC : 0 < C),
  ∃ δ : ℝ, 0 < δ ∧
    ∀ (p : PMF (LatticeSite d))
      (hSub : ∀ b : Fin d.val,
        HasSubgaussianMGF (fun z : LatticeSite d => (z b : ℝ)) c p.toMeasure)
      (ν : Measure ℝ) [IsProbabilityMeasure ν]
      (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
      (hAbs : Integrable (fun r : ℝ => |r|) ν)
      (l n : ℕ+) (hn : n.val ≤ l.val ^ 2)
      (g : ((ℕ+ × LatticeSite d) → ℝ) → ℝ)
      (hMeas : Measurable g) (hPos : ∀ η, 0 < g η),
      let P := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
      (∫⁻ η, (ENNReal.ofReal (g η)) ^ (-θ / (1 - θ)) ∂P) ≤ ENNReal.ofReal C →
      (∀ x ∈ coarseLatticeCell l 0,
        (∫⁻ η, ENNReal.ofReal (g η) *
          normalizedPointToPlanePartitionFunction p ν β hExp η
            0 n.val (Nat.zero_le _) x ∂P) ≤ ENNReal.ofReal δ) →
      normalizedFreeEnergy p ν β hExp hAbs ≤ Real.log (1 / 2) / (θ * (n.val : ℝ)) ∧
        normalizedFreeEnergy p ν β hExp hAbs < 0
)
```

## Related results

- [Theorem 19.6 · Separating good and exceptional paths under a tilt](../results/DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_le_of_good_paths.md) · Changes of measure and negative free energy
- [Theorem 19.1 · Single-event criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell.md) · Changes of measure and negative free energy
- [Theorem 19.2 · For β ≥ 0, normalized free energy is negative exactly above the weak-disorder threshold](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md) · Changes of measure and negative free energy
- [Theorem 19.3 · Strong and very strong disorder for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md) · Changes of measure and negative free energy

## Cite this result

[DP, Theorem 19.7] · `\cite[Theorem~19.7]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 19.7 in the bibliography](../bibliography.html?q=19.7)

- [Stefan Junk, Hubert Lacoin · Proposition 3.1, Lemmas 3.2–3.3 and Proposition 4.1, pp. 95–97, and §4.3, pp. 99–100 (JL26a)](../bibliography.html#JL26a-sj)
- [Hubert Lacoin · Section 4, equations (4.36)–(4.49) (Lac10)](../bibliography.html#Lac10-r3)

Compare coarse graining in Lacoin and size bias in Junk and Lacoin. The library separates the pathwise tilt from restriction to one block. The sufficient criterion requires a bound uniform over the specified starting sites.

**Single starting cell** · Hubert Lacoin · [New Bounds for the Free Energy of Directed Polymers in Dimension 1 + 1 and 1 + 2](https://doi.org/10.1007/s00220-009-0957-3) · [Communications in Mathematical Physics 294(2) (2010), 471–503](https://doi.org/10.1007/s00220-009-0957-3) · Published text · [arXiv 0901.0699v3](https://arxiv.org/pdf/0901.0699v3)

Published version · (4.36)–(4.41), p. 488, and (4.42)–(4.48), p. 489 · arXiv 0901.0699v3 · (4.36)–(4.48), pp. 17–18 · The relevant equation numbers agree. Page references differ.

In (4.48) the same function works uniformly for all starts in the reference cell. The library uses translation to handle every cell and gives an explicit negative bound conditional on the stated weighted estimate.

**Comparison** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

Proposition 3.1, p. 95, and Lemma 3.2, p. 96

Junk and Lacoin combine a bound for one event with a fractional moment criterion. The library uses a positive weight with a bounded negative moment and requires the same weighted estimate for every start in one cell. The free energy bound also uses the stated control of the walk increments.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Lacoin · Junk and Lacoin**. Change of measure on a starting cell. Lacoin, (4.41)–(4.48), pp. 488–489 · Junk and Lacoin, Proposition 3.1 and Lemmas 3.2–3.3, pp. 95–97, Proposition 4.1, p. 97, and §4.3, pp. 99–100. Comparison from the recorded source review. The existence of one event for all starting sites in a cell is a hypothesis. No specific successful event is asserted.

- Hubert Lacoin · [New Bounds for the Free Energy of Directed Polymers in Dimension 1 + 1 and 1 + 2](https://doi.org/10.1007/s00220-009-0957-3) · [Communications in Mathematical Physics 294(2) (2010), 471–503](https://doi.org/10.1007/s00220-009-0957-3) · [arXiv 0901.0699v3](https://arxiv.org/pdf/0901.0699v3) · [Passage](https://doi.org/10.1007/s00220-009-0957-3)

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

## Proof idea

Translate the weight for the cell containing the origin to every other cell. Translation preserves the environment law and carries the starting sites into the original cell. Both moment bounds therefore hold with the same constants in each cell. Apply the block criterion.

## Lean implementation

The proof uses library results on product measures, tilts and fractional moments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/strong.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction_one_cell.json)
