# Theorem 7.42 · Marginal law under a tilt along a path

[Numbered index](../numbers.html#n7.42) · [DP, Theorem 7.42]

Reader’s guide · Changes of measure and coarse graining · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.TiltedBlocksAndDisorder
#check DirectedPolymer.identDistrib_block_pathTiltedDisorderMeasure
```

[Dependency map](../maps/DirectedPolymer.identDistrib_block_pathTiltedDisorderMeasure.html) · [Text](../maps/DirectedPolymer.identDistrib_block_pathTiltedDisorderMeasure.md) · [Data](../maps/DirectedPolymer.identDistrib_block_pathTiltedDisorderMeasure.json)

## Mathematical statement

**Assumptions**

For tilts use the prescribed independent coordinates and finite exponential moments on the tilted sites. The abstract independence result needs independent almost everywhere measurable coordinates.

For a fixed path and a finite set of observed space-time sites, tilting along the whole path gives the same observed law as tilting just the path’s arrivals in that set. These arrivals have distinct times and the restricted tilt gives a probability measure.

## Comparison with the literature

**Related argument**

The change of law is restricted to selected coordinates. Independence outside the block is the step used in coarse graining.

[Compare by topic](../comparisons.html#n7.42)

## Setting and notation

- In the exponential model ν is the one-site law. An admissible β has finite E[exp(βω)]. Write λ(β) = log E[exp(βω)] and Y = exp(βω − λ(β)) for a normalized weight.
- Wₙ is the normalized partition function over n arrivals from the specified start, with free endpoint. Expectations of Wₙ are taken over the field. W∞ denotes its limit when it exists. Lean uses a lower limit.

## Scope

- Restricting the observed law is different from asserting equality of the full tilted measures.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.TiltedBlocksAndDisorder.FixedPathBlock

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.TiltedBlocksAndDisorder
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem identDistrib_block_pathTiltedDisorderMeasure : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
  (a : PathIncrements d (N - m)) (B : Finset (ℕ+ × LatticeSite d)),
  let X := fun η (j : ↥B) => ω j.val η
  let Q := P.withDensity (fun η => ENNReal.ofReal
    (finiteEnvironmentTiltDensity (fun _ : ↥B => ν)
      (Finset.univ.filter (fun j : ↥B => j.val ∈ spineSites m N hmN x a))
      (fun _ => β)
      (fun _ _ => hExp) (X η)))
  Set.InjOn (fun j : ↥B => j.val.1)
    (Finset.univ.filter (fun j : ↥B => j.val ∈ spineSites m N hmN x a) : Set ↥B) ∧
    IsProbabilityMeasure Q ∧
    IdentDistrib X X (pathTiltedDisorderMeasure ν β hExp P ω m N hmN x a) Q
)
```

## Related results

- [Theorem 5.7 · Independence and one-site laws after tilting](../results/DirectedPolymer.iIndepFun_and_identDistrib_finite_environment_tilt.md) · Free energy and critical points
- [Theorem 7.30 · Independence of site variables under a path tilt](../results/DirectedPolymer.pathTiltedDisorderMeasure_spec.md) · Changes of measure and coarse graining
- [Theorem 7.33 · Independence of disjoint blocks along the path](../results/DirectedPolymer.iIndepFun_and_identDistrib_spineBlock.md) · Changes of measure and coarse graining
- [Theorem 7.41 · Marginal law of a tilted environment](../results/DirectedPolymer.identDistrib_restrict_finite_environment_tilt.md) · Changes of measure and coarse graining
- [Theorem 7.43 · Independence for disjoint coordinate sets](../results/DirectedPolymer.iIndepFun_of_disjoint_coordinate_sets.md) · Changes of measure and coarse graining

## Cite this result

[DP, Theorem 7.42] · `\cite[Theorem~7.42]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 7.42 in the bibliography](../bibliography.html?q=7.42)

- [Stefan Junk, Hubert Lacoin · (2)–(4), pp. 89–91, Lemmas 3.2–3.3, pp. 96–97, and §4.3 (JL26a)](../bibliography.html#JL26a-sb)
- [Hubert Lacoin · (4.41), p. 488, and (4.42)–(4.45), p. 489 (Lac10)](../bibliography.html#Lac10-sj)

These are statements about restricting a change of law and separating groups of coordinates. The coarse-graining application uses independence outside the chosen block.

**Tilt along a fixed path** · Hubert Lacoin · [New Bounds for the Free Energy of Directed Polymers in Dimension 1 + 1 and 1 + 2](https://doi.org/10.1007/s00220-009-0957-3) · [Communications in Mathematical Physics 294(2) (2010), 471–503](https://doi.org/10.1007/s00220-009-0957-3) · Published text · [arXiv 0901.0699v3](https://arxiv.org/pdf/0901.0699v3)

Published version · (4.41), p. 488, and (4.42)–(4.45), p. 489 · arXiv 0901.0699v3 · (4.41)–(4.45), pp. 17–18 · The relevant equation numbers agree. Page references differ.

The product law after (4.43) permits restriction to the path arrivals in one observed block. The library gives the equality of observed laws for any finite block. Distinct arrival times prevent double counting.

**Comparison** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

(2)–(4), pp. 89–91, Lemmas 3.2–3.3, pp. 96–97, and §4.3

Check the walk law, moment assumptions and strictness of the threshold in the indicated passage.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**H. Lacoin**. New bounds for the free energy of directed polymers in dimension 1+1 and 1+2. Communications in Mathematical Physics 294 · (2.1)–(2.3), p. 475 · (3.1)–(3.23), pp. 478–481 · (4.23)–(4.24), p. 486 · (4.36)–(4.48), pp. 488–489. Passage checked. Lacoin studies simple symmetric walk in one and two spatial dimensions. Coarse graining groups paths by the cells they reach at the block boundaries. A negative tilt in (3.19) requires a negative exponential moment beyond the positive parameters in (1.4). The library specifies the moments needed for each tilt. It treats the change of measure and the sum over destination cells separately.

- Hubert Lacoin · [New Bounds for the Free Energy of Directed Polymers in Dimension 1 + 1 and 1 + 2](https://doi.org/10.1007/s00220-009-0957-3) · [Communications in Mathematical Physics 294(2) (2010), 471–503](https://doi.org/10.1007/s00220-009-0957-3) · [arXiv 0901.0699v3](https://arxiv.org/pdf/0901.0699v3) · [Passage](https://doi.org/10.1007/s00220-009-0957-3)

**S. Junk and H. Lacoin**. Coincidence of critical points for directed polymers for general environments and random walks. Journal, (4), p. 91, Lemma 3.3, p. 97, (25)–(26), p. 98, and §4.3, starting on p. 99. Pilot comparison. The meeting sum starts at one for a general step law. Their definition of the critical parameter takes a supremum over β ≥ 0 using a non-strict inequality. At a fixed β where the product equals one the geometric series diverges. The library considers admissible real β individually, without requiring all exponential moments. Lemma 3.3 describes replacement along the walk. Section 4.3 uses independent translated blocks. The lower bound (25) concerns a value at least u. The library assumes a value strictly larger than u. To transfer such a lower bound, take level 2u with a smaller exponent loss, then absorb the constant and log 2 for sufficiently large u. This is a mathematical comparison only.

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://doi.org/10.2140/om.2026.3.89)

## Proof idea

The arrival times identify distinct tilted sites. Restrict the tilt to arrivals among the observed sites. Both tilts preserve independence and give identical marginal laws on those sites.

## Lean implementation

The library uses finite tilts, product measures, independent blocks and earlier free-energy estimates. The source notes distinguish the companion arguments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/changes-of-measure.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.identDistrib_block_pathTiltedDisorderMeasure.json)
