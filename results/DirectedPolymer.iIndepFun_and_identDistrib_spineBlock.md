# Theorem 7.33 · Independence of disjoint blocks along the path

[Numbered index](../numbers.html#n7.33) · [DP, Theorem 7.33]

Reader’s guide · Changes of measure and coarse graining · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Spine
#check DirectedPolymer.iIndepFun_and_identDistrib_spineBlock
```

[Dependency map](../maps/DirectedPolymer.iIndepFun_and_identDistrib_spineBlock.html) · [Text](../maps/DirectedPolymer.iIndepFun_and_identDistrib_spineBlock.md) · [Data](../maps/DirectedPolymer.iIndepFun_and_identDistrib_spineBlock.json)

## Mathematical statement

**Assumptions**

The original disorder variables are independent with common law ν. Its exponential moment at β is finite. The time blocks are deterministic, lie within the time horizon and have disjoint arrival times.

In each block record the walk increments and the disorder on the arrival layers, translating space so the block starts at the origin. With independent, identically distributed disorder, the observations on deterministic blocks with disjoint arrival times are independent under the joint size-biased law of the path and disorder. Each observation has the same distribution as in a fresh block of the same duration sampled under its own joint size-biased law, starting at time zero at the origin.

## Comparison with the literature

**Deduction**

With independent, identically distributed disorder, translate each block so that its starting site is the origin. For deterministic blocks with disjoint arrival times, the resulting observations are independent under the joint size-biased law.

[Compare by topic](../comparisons.html#n7.33)

## Setting and notation

- In the exponential model ν is the one-site law. An admissible β has finite E[exp(βω)]. Write λ(β) = log E[exp(βω)] and Y = exp(βω − λ(β)) for a normalized weight.
- Wₙ is the normalized partition function over n arrivals from the specified start, with free endpoint. Expectations of Wₙ are taken over the field. W∞ denotes its limit when it exists. Lean uses a lower limit.

## Scope

- For different durations the block laws can differ. Equal durations give a common one-block success probability.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.SpineBlocks.IIndepFunAndIdentDistribSpineBlock

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Spine
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem iIndepFun_and_identDistrib_spineBlock : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
  {ι : Type v} (r s : ι → ℕ)
  (hmr : ∀ i, m ≤ r i) (hrs : ∀ i, r i + s i ≤ N)
  (hdisj : Pairwise fun i j =>
    Disjoint (Set.Ioc (r i) (r i + s i)) (Set.Ioc (r j) (r j + s j))),
  let J := sizeBiasedPathDisorderMeasure p ν β hExp P ω m N hmN x
  let Z := fun (i : ι) (z : PathIncrements d (N - m) × Ω) =>
    spineBlock m N x z.1 (fun j => ω j z.2) (r i) (s i) (hmr i) (hrs i)
  iIndepFun Z J ∧ ∀ i,
    IdentDistrib (Z i)
      (fun z : PathIncrements d (s i) × Ω =>
        spineBlock 0 (s i) 0 z.1 (fun j => ω j z.2) 0 (s i)
          (Nat.zero_le _) (by omega))
      J (sizeBiasedPathDisorderMeasure p ν β hExp P ω 0 (s i) (Nat.zero_le _) 0)
)
```

## Related results

- [Definition 7.13 · Exceedance event over successive blocks](../results/DirectedPolymer.blockPartitionFunctionExceedanceEvent.md) · Changes of measure and coarse graining
- [Definition 7.28 · A block viewed from the current path position](../results/DirectedPolymer.spineBlock.md) · Changes of measure and coarse graining
- [Theorem 7.36 · Probability of no success in independent trials](../results/DirectedPolymer.probability_no_success_eq_prod.md) · Changes of measure and coarse graining
- [Theorem 7.34 · Independence of block partition functions along a path](../results/DirectedPolymer.iIndepFun_and_identDistrib_partitionFunction_along_spine.md) · Changes of measure and coarse graining

## Cite this result

[DP, Theorem 7.33] · `\cite[Theorem~7.33]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 7.33 in the bibliography](../bibliography.html?q=7.33)

- [Stefan Junk, Hubert Lacoin · §3.3, Lemma 3.3, p. 97, and §4.3 (JL26a)](../bibliography.html#JL26a-sh)

Given the walk, the time layers in distinct blocks are independent. After translation, each block’s conditional law depends only on the increments in that block. Independence of the increments then gives independence under the joint size-biased law.

**Comparison** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

§3.3, Lemma 3.3, p. 97, and §4.3

Junk and Lacoin use independent partition functions on successive blocks of equal duration in §4.3, pp. 99–100. Their earlier paper (arXiv:2402.02562v3, Lemma 5.1, p. 11) gives the argument explicitly. Here the observations include the increments and all the translated disorder on the arrival layers. Block durations may differ.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**S. Junk and H. Lacoin**. Coincidence of critical points for directed polymers for general environments and random walks. Journal, (4), p. 91, Lemma 3.3, p. 97, (25)–(26), p. 98, and §4.3, starting on p. 99. Pilot comparison. The meeting sum starts at one for a general step law. Their definition of the critical parameter takes a supremum over β ≥ 0 using a non-strict inequality. At a fixed β where the product equals one the geometric series diverges. The library considers admissible real β individually, without requiring all exponential moments. Lemma 3.3 describes replacement along the walk. Section 4.3 uses independent translated blocks. The lower bound (25) concerns a value at least u. The library assumes a value strictly larger than u. To transfer such a lower bound, take level 2u with a smaller exponent loss, then absorb the constant and log 2 for sufficiently large u. This is a mathematical comparison only.

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://doi.org/10.2140/om.2026.3.89)

## Proof idea

Conditional on the path, disjoint blocks use distinct time layers. After translating each block to its starting site, its field law depends only on its own increments. Average over the independent blocks of increments to obtain the product law.

## Lean implementation

The library uses finite tilts, product measures, independent blocks and earlier free-energy estimates. The source notes distinguish the companion arguments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/changes-of-measure.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.iIndepFun_and_identDistrib_spineBlock.json)
