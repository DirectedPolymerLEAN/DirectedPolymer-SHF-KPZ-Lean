# Theorem 12.10 · Disorder phases from the mean at the first crossing

[Numbered index](../numbers.html#n12.10) · [DP, Theorem 12.10]

Reader’s guide · Crossings and moments in weak disorder · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.FirstCrossings.A3
#check DirectedPolymer.disorderPhases_iff_first_crossing_mean
```

[Dependency map](../maps/DirectedPolymer.disorderPhases_iff_first_crossing_mean.html) · [Text](../maps/DirectedPolymer.disorderPhases_iff_first_crossing_mean.md) · [Data](../maps/DirectedPolymer.disorderPhases_iff_first_crossing_mean.json)

## Mathematical statement

**Assumptions**

Use the given walk law, an independent environment of common law ν and an admissible β. Fix the starting site unless the bound explicitly ranges over starts. The fixed crossing level A exceeds one.

Fix A > 1. Strong disorder holds exactly when the unconditional mean of the crossing value is one. Weak disorder holds exactly when that mean is less than one.

## Comparison with the literature

**Deduction**

Assign zero to the crossing value on paths that never hit. The remaining terminal contribution on those paths distinguishes the phases in the limit.

**Outstanding reference question**

- Compare the relevant passage with the complete Annales de l’ENS article. The publisher’s sample covers only pp. 827–829.

[Compare by topic](../comparisons.html#n12.10)

## Setting and notation

- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- The crossing value is zero on paths which never cross. The expectation includes those paths.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.FirstCrossings.A3

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.FirstCrossings.A3
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem disorderPhases_iff_first_crossing_mean : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
  (A : ℝ) (hA : 1 < A),
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  let H := valueAtFirstCrossing W (ENNReal.ofReal A)
  (StrongDisorder p ν β hExp P ω x ↔ (∫⁻ ζ, H ζ ∂P) = 1) ∧
    (WeakDisorder p ν β hExp P ω x ↔ (∫⁻ ζ, H ζ ∂P) < 1)
)
```

## Related results

- [Theorem 12.3 · First downward crossing criterion for a fixed negative moment](../results/DirectedPolymer.uniform_negative_moment_bound_iff_first_downcrossing_moment.md) · Crossings and moments in weak disorder
- [Theorem 12.7 · The first crossing is a stopping time](../results/DirectedPolymer.isStoppingTime_firstCrossingTime_normalizedPointToPlane.md) · Crossings and moments in weak disorder
- [Definition 12.5 · Value at the first crossing](../results/DirectedPolymer.valueAtFirstCrossing.md) · Crossings and moments in weak disorder
- [Theorem 12.9 · Limiting mean identity and crossing probability bound](../results/DirectedPolymer.normalizedPointToPlane_first_crossing_identity_and_probability_le.md) · Crossings and moments in weak disorder
- [Theorem 12.1 · Weak disorder criterion via a uniform moment bound of order 1 < p < 2](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md) · Crossings and moments in weak disorder
- [Theorem 12.2 · Weak disorder criterion via a uniform negative moment bound](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.md) · Crossings and moments in weak disorder

## Cite this result

[DP, Theorem 12.10] · `\cite[Theorem~12.10]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 12.10 in the bibliography](../bibliography.html?q=12.10)

- [Stefan Junk, Hubert Lacoin · Equations (3.12) and (3.24) (JL25)](../bibliography.html#JL25-r3)
- [Stefan Junk, Hubert Lacoin · Lemma 4.3 and its proof, equation (23) (JL26b)](../bibliography.html#JL26b-r2)

In strong disorder the remaining term vanishes. In weak disorder the limit is positive almost surely and the probability of never hitting is positive, so the mean at the crossing is strictly less than one.

**Crossing mean and the two phases** · Stefan Junk, Hubert Lacoin · [Strong disorder and very strong disorder are equivalent for directed polymers](https://doi.org/10.24033/asens.002649) · [Annales scientifiques de l’École normale supérieure 59(4) (2026), 827–865](https://doi.org/10.24033/asens.002649) · [Passage checked in arXiv 2402.02562v3](https://arxiv.org/pdf/2402.02562v3)

§2.1, p. 3, and proof of Lemma 4.3 (23), p. 10 · These numbers refer to arXiv 2402.02562v3. The published excerpt ends on p. 829.

Equation (23) gives the strong-disorder implication in the bounded setting. The converse and the weak-disorder characterization use the non-crossing term. For each fixed level above one the probability of never hitting is positive. The mean includes zero on a miss.

**Stopping at the first crossing** · Stefan Junk, Hubert Lacoin · [The Tail Distribution of the Partition Function for Directed Polymers in the Weak Disorder Phase](https://doi.org/10.1007/s00220-025-05246-0) · [Communications in Mathematical Physics 406(3) (2025), article 48](https://doi.org/10.1007/s00220-025-05246-0) · Published text · [arXiv 2405.04335v3](https://arxiv.org/pdf/2405.04335v3)

Published version · §2.3 before (2.11), p. 5, and §3.3, (3.22)–(3.24), p. 15. The first crossing decomposition is (3.24). · arXiv 2405.04335v3 · §2.3 before (2.11), p. 4, and §3.3, (3.22)–(3.24), pp. 13–14 · The split in (3.24) is for an order strictly above one in both versions. The first moment identities require a separate argument.

The paper estimates a higher moment. For the phase criterion here the crossing mean is unconditional, with zero on a miss. A level above one leaves positive probability of no crossing. The limit contributes there in weak disorder and vanishes in strong disorder.

**Source status** · The preprint locations have been checked in the indicated versions. Published numbering is unconfirmed for those passages.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Junk and Lacoin**. Partition function crossings. Junk and Lacoin, 2402.02562v3, pp. 5 and 10, (9), Lemma 4.3 (22)–(23) · Junk and Lacoin (2025), §2.3 before (2.11), p. 5, and (3.22)–(3.24), p. 15. Comparison from the recorded source review. A hit includes equality. The preprint takes simple symmetric walk and nonnegative inverse temperature, with exponential moments of all orders. In the strong disorder argument of Lemma 4.3 the normalized partition function tends to zero and the overshoot is bounded. The separate 2025 paper splits a higher moment by the first hit. At a level greater than one the library keeps the contribution on paths that never hit, which is positive in weak disorder.

- Stefan Junk, Hubert Lacoin · [Strong disorder and very strong disorder are equivalent for directed polymers](https://doi.org/10.24033/asens.002649) · [Annales scientifiques de l’École normale supérieure 59(4) (2026), 827–865](https://doi.org/10.24033/asens.002649) · [arXiv 2402.02562v3](https://arxiv.org/pdf/2402.02562v3) · [Passage](https://arxiv.org/pdf/2402.02562v3#page=10)

- Stefan Junk, Hubert Lacoin · [The Tail Distribution of the Partition Function for Directed Polymers in the Weak Disorder Phase](https://doi.org/10.1007/s00220-025-05246-0) · [Communications in Mathematical Physics 406(3) (2025), article 48](https://doi.org/10.1007/s00220-025-05246-0) · [arXiv 2405.04335v3](https://arxiv.org/pdf/2405.04335v3) · [Passage](https://doi.org/10.1007/s00220-025-05246-0)

## Proof idea

In strong disorder the limit vanishes, so the crossing contribution has mean one. In weak disorder the limit is positive almost surely. Since the threshold exceeds one, the probability of never crossing is positive. The contribution from those paths makes the mean crossing value strictly less than one.

## Lean implementation

The implementation uses the library’s filtration, stopping rule and partition function limit.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/crossings.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.disorderPhases_iff_first_crossing_mean.json)
