# Theorem 7.34 · Independence of block partition functions along a path

[Numbered index](../numbers.html#n7.34) · [DP, Theorem 7.34]

Reader’s guide · Changes of measure and coarse graining · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Spine
#check DirectedPolymer.iIndepFun_and_identDistrib_partitionFunction_along_spine
```

[Dependency map](../maps/DirectedPolymer.iIndepFun_and_identDistrib_partitionFunction_along_spine.html) · [Text](../maps/DirectedPolymer.iIndepFun_and_identDistrib_partitionFunction_along_spine.md) · [Data](../maps/DirectedPolymer.iIndepFun_and_identDistrib_partitionFunction_along_spine.json)

## Mathematical statement

**Assumptions**

The original disorder variables are independent with common law ν. Its exponential moment at β is finite. The time blocks are deterministic, lie within the time horizon and have disjoint arrival times.

Under the joint law, normalized point-to-plane partition functions starting at the spine positions of deterministic blocks with disjoint arrival times are independent. Each has the size-biased distribution for its own duration starting at the origin.

## Comparison with the literature

**Deduction**

With independent, identically distributed disorder, translate each block so that its starting site is the origin. For deterministic blocks with disjoint arrival times, the resulting observations are independent under the joint size-biased law.

[Compare by topic](../comparisons.html#n7.34)

## Setting and notation

- In the exponential model ν is the one-site law. An admissible β has finite E[exp(βω)]. Write λ(β) = log E[exp(βω)] and Y = exp(βω − λ(β)) for a normalized weight.
- Wₙ is the normalized partition function over n arrivals from the specified start, with free endpoint. Expectations of Wₙ are taken over the field. W∞ denotes its limit when it exists. Lean uses a lower limit.

## Scope

- For different durations the block laws can differ. Equal durations give a common one-block success probability.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.SpineBlocks.IIndepFunAndIdentDistribPartitionFunctionAlongSpine

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Spine
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem iIndepFun_and_identDistrib_partitionFunction_along_spine : (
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
    normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j z.2)
      (r i) (r i + s i) (Nat.le_add_right _ _)
      (pathPosition m N x z.1 ⟨r i, hmr i, by have := hrs i; omega⟩)
  iIndepFun Z J ∧ ∀ i,
    IdentDistrib (Z i)
      (fun η => normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 (s i) (Nat.zero_le _) 0)
      J (sizeBiasedDisorderMeasure p ν β hExp P ω 0 (s i) (Nat.zero_le _) 0)
)
```

## Related results

- [Definition 7.13 · Exceedance event over successive blocks](../results/DirectedPolymer.blockPartitionFunctionExceedanceEvent.md) · Changes of measure and coarse graining
- [Definition 7.28 · A block viewed from the current path position](../results/DirectedPolymer.spineBlock.md) · Changes of measure and coarse graining
- [Theorem 7.36 · Probability of no success in independent trials](../results/DirectedPolymer.probability_no_success_eq_prod.md) · Changes of measure and coarse graining
- [Theorem 7.33 · Independence of disjoint blocks along the path](../results/DirectedPolymer.iIndepFun_and_identDistrib_spineBlock.md) · Changes of measure and coarse graining
- [Theorem 7.35 · Probability that no block partition function exceeds a threshold along the distinguished path](../results/DirectedPolymer.probability_all_partitionFunctions_along_spine_le.md) · Changes of measure and coarse graining

## Cite this result

[DP, Theorem 7.34] · `\cite[Theorem~7.34]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 7.34 in the bibliography](../bibliography.html?q=7.34)

- [Stefan Junk, Hubert Lacoin · §3.3, Lemma 3.3, p. 97, and §4.3 (JL26a)](../bibliography.html#JL26a-sh)

The size-biased representation gives the conditional field law. To obtain independence on disjoint deterministic blocks, translate each block by the position at its start and use independence of increments and disjoint layers. Equality belongs to the complement of a strict exceedance.

**Comparison** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

§3.3, Lemma 3.3, p. 97, and §4.3

In §4.3, pp. 99–100, Junk and Lacoin use independence for successive blocks of equal duration. Here deterministic blocks may have different durations. Each partition function has the size-biased distribution for its own duration.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**S. Junk and H. Lacoin**. Coincidence of critical points for directed polymers for general environments and random walks. Journal, (4), p. 91, Lemma 3.3, p. 97, (25)–(26), p. 98, and §4.3, starting on p. 99. Pilot comparison. The meeting sum starts at one for a general step law. Their definition of the critical parameter takes a supremum over β ≥ 0 using a non-strict inequality. At a fixed β where the product equals one the geometric series diverges. The library considers admissible real β individually, without requiring all exponential moments. Lemma 3.3 describes replacement along the walk. Section 4.3 uses independent translated blocks. The lower bound (25) concerns a value at least u. The library assumes a value strictly larger than u. To transfer such a lower bound, take level 2u with a smaller exponent loss, then absorb the constant and log 2 for sufficiently large u. This is a mathematical comparison only.

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://doi.org/10.2140/om.2026.3.89)

## Proof idea

Each block partition function is a measurable function of its translated block. Apply independence of the blocks and identify the environment marginal of each block with the size-biased law for its duration.

## Lean implementation

The library uses finite tilts, product measures, independent blocks and earlier free-energy estimates. The source notes distinguish the companion arguments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/changes-of-measure.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.iIndepFun_and_identDistrib_partitionFunction_along_spine.json)
