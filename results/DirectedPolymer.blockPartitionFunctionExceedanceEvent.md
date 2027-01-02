# Definition 7.13 · Exceedance event over successive blocks

[Numbered index](../numbers.html#n7.13) · [DP, Definition 7.13]

Reader’s guide · Changes of measure and coarse graining · definition · Source checks of 25 December 2026

```lean
import DirectedPolymer.RandomEnvironment.BlockPartitionFunctionExceedanceEvent
#check DirectedPolymer.blockPartitionFunctionExceedanceEvent
```

[Dependency map](../maps/DirectedPolymer.blockPartitionFunctionExceedanceEvent.html) · [Text](../maps/DirectedPolymer.blockPartitionFunctionExceedanceEvent.md) · [Data](../maps/DirectedPolymer.blockPartitionFunctionExceedanceEvent.json)

## Mathematical statement

**Assumptions**

Use normalized partition functions at an admissible parameter. The tail is a hypothesis on their probabilities. The square-root bound in 7.12 uses simple symmetric walk and independent disorder variables with common law ν.

Evaluate the normalized point-to-plane partition function for k blocks of duration s, starting at times m, m + s, …, m + (k − 1)s and at each site in a finite set Λ. The event occurs if at least one value strictly exceeds u. With no blocks or no sites the event is empty.

## Setting and notation

- In the exponential model ν is the one-site law. An admissible β has finite E[exp(βω)]. Write λ(β) = log E[exp(βω)] and Y = exp(βω − λ(β)) for a normalized weight.
- Wₙ is the normalized partition function over n arrivals from the specified start, with free endpoint. Expectations of Wₙ are taken over the field. W∞ denotes its limit when it exists. Lean uses a lower limit.

## Scope

- The index k counts blocks. The set Λ specifies sites, and every block starts from each prescribed site separately.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.RandomEnvironment.BlockPartitionFunctionExceedanceEvent

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.RandomEnvironment.BlockPartitionFunctionExceedanceEvent
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
noncomputable def blockPartitionFunctionExceedanceEvent {d : ℕ+}
    {Ω : Type u} (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (m s k : ℕ) (Λ : Finset (LatticeSite d)) (u : ℝ≥0∞) : Set Ω :=
  {η | ∃ i : Fin k, ∃ y ∈ Λ,
    u < normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η)
      (m + i.val * s) (m + i.val * s + s) (Nat.le_add_right _ _) y}
```

## Related results

- [Theorem 5.27 · Negative normalized free energy from fractional moments of point-to-point partition functions](../results/DirectedPolymer.normalized_free_energy_neg_of_endpoint_fractional_moment_sum_lt_one.md) · Free energy and critical points
- [Theorem 7.21 · Fractional moment bound for the normalized partition function via an event](../results/DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_sizeBiasedDisorderMeasure_event.md) · Changes of measure and coarse graining
- [Theorem 7.35 · Probability that no block partition function exceeds a threshold along the distinguished path](../results/DirectedPolymer.probability_all_partitionFunctions_along_spine_le.md) · Changes of measure and coarse graining
- [Theorem 7.12 · Square-root moment bound from a short-block tail](../results/DirectedPolymer.exists_small_sqrt_moment_simpleSymmetric_of_logarithmic_short_block_tail.md) · Changes of measure and coarse graining
- [Definition 7.14 · Logarithmic short-block tail condition](../results/DirectedPolymer.HasLogarithmicShortBlockTail.md) · Changes of measure and coarse graining

## Cite this result

[DP, Definition 7.13] · `\cite[Definition~7.13]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Definition 7.13 in the bibliography](../bibliography.html?q=7.13)

- [Francis Comets, Vincent Vargas · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273 (CV06)](../bibliography.html#CV06-sa)
- [Stefan Junk, Hubert Lacoin · (2)–(4), pp. 89–91, Lemmas 3.2–3.3, pp. 96–97, and §4.3 (JL26a)](../bibliography.html#JL26a-sb)

Junk and Lacoin allow every block start that fits in Proposition 4.1. Here the starts are equally spaced and the partition function must strictly exceed the threshold.

**Convention** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf)

Proposition 4.1, p. 97, and §4.3, p. 99

Proposition 4.1 allows every starting time at which the block fits and includes equality at the threshold. In the definition of Aₙ, read the pair as (m, y), with starting time m first and site y second, as in (23)–(24). Here consecutive start times differ by the block duration, the set of starting sites may be any finite set and the exceedance is strict. The definition also allows zero duration.

**Convention** · Francis Comets, Vincent Vargas · [Majorizing multiplicative cascades for directed polymers in random media](https://alea.impa.br/articles/v2/02-11.pdf) · [ALEA, Latin American Journal of Probability and Mathematical Statistics 2 (2006), 267–277](https://alea.impa.br/articles/v2/02-11.pdf) · [Article text](https://alea.impa.br/articles/v2/02-11.pdf#page=7) · [arXiv math/0510525v1](https://arxiv.org/pdf/math/0510525v1)

Published version · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273 · arXiv math/0510525v1 · (2.1)–(2.2), p. 3 and proof of Theorem 3.3, (3.4), pp. 7–8 · The line after (2.1) in arXiv v1, p. 3, reverses the starting site and endpoint of the walk. It gives the direction from x to 0. The journal, p. 270, defines Wₙ(x) for a walk from 0 to x, as required by (2.2) and used in the library. Both editions use (3.4) for the fractional moment inequality. The paper treats simple random walk. For a general step law, the countable sums also need justification.

The split sums over an intermediate site. The walk starts at the origin. Each step weights the arrival, including the last. For the fractional moment bound, split into independent time blocks and use subadditivity of the power between zero and one.

## Other comparisons for the topic

Convention. Compare the settings before attributing a full Lean statement to a cited work.

**S. Junk and H. Lacoin**. Coincidence of critical points for directed polymers for general environments and random walks. Journal, (4), p. 91, Lemma 3.3, p. 97, (25)–(26), p. 98, and §4.3, starting on p. 99. Pilot comparison. The meeting sum starts at one for a general step law. Their definition of the critical parameter takes a supremum over β ≥ 0 using a non-strict inequality. At a fixed β where the product equals one the geometric series diverges. The library considers admissible real β individually, without requiring all exponential moments. Lemma 3.3 describes replacement along the walk. Section 4.3 uses independent translated blocks. The lower bound (25) concerns a value at least u. The library assumes a value strictly larger than u. To transfer such a lower bound, take level 2u with a smaller exponent loss, then absorb the constant and log 2 for sufficiently large u. This is a mathematical comparison only.

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://doi.org/10.2140/om.2026.3.89)

**F. Comets and V. Vargas**. Majorizing multiplicative cascades for directed polymers in random media. Journal article · (2.1)–(2.3), p. 270, and proof of Theorem 3.3, (3.4), p. 273. Passage checked. The simple-walk decomposition cuts a normalized path at a deterministic time. In the fractional moment argument one sums the endpoint contributions after raising each to a power less than one. The library also gives deterministic identities with arbitrary positive weights, infinite sums and a separate endpoint criterion.

- Francis Comets, Vincent Vargas · [Majorizing multiplicative cascades for directed polymers in random media](https://alea.impa.br/articles/v2/02-11.pdf) · [ALEA, Latin American Journal of Probability and Mathematical Statistics 2 (2006), 267–277](https://alea.impa.br/articles/v2/02-11.pdf) · [arXiv math/0510525v1](https://arxiv.org/pdf/math/0510525v1) · [Article text](https://alea.impa.br/articles/v2/02-11.pdf) · [Passage](https://alea.impa.br/articles/v2/02-11.pdf#page=4)

## Lean implementation

The proofs use earlier results on paths, fractional moments, changes of measure and sums in Mathlib. The short-block deduction uses the library’s construction along a distinguished path.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/changes-of-measure.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.blockPartitionFunctionExceedanceEvent.json)
