# Theorem 11.16 · Weak disorder and integrability of the all-time supremum of Wₙ

[Numbered index](../numbers.html#n11.16) · [DP, Theorem 11.16]

Reader’s guide · Convex order and disorder phases · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.StoppedMoments.C3
#check DirectedPolymer.weakDisorder_iff_lintegral_iSup_lt_top
```

[Dependency map](../maps/DirectedPolymer.weakDisorder_iff_lintegral_iSup_lt_top.html) · [Text](../maps/DirectedPolymer.weakDisorder_iff_lintegral_iSup_lt_top.md) · [Data](../maps/DirectedPolymer.weakDisorder_iff_lintegral_iSup_lt_top.json)

## Mathematical statement

**Assumptions**

Use the given walk law, an independent environment of common law ν and an admissible β. Fix the starting site unless the bound explicitly ranges over starts.

For admissible β, weak disorder holds exactly when the supremum over time of the normalized partition function has finite expectation.

## Comparison with the literature

**Deduction**

Junk gives the implication from weak disorder to an integrable maximum. In the reverse direction domination gives uniform integrability and preservation of the mean.

[Junk (2022) · Theorem 1.1(i)](https://doi.org/10.1007/s00220-021-04259-9)

Junk derives integrability of the all-time maximum from weak disorder. For the reverse direction the maximum dominates the martingale. Uniform integrability preserves the mean and yields weak disorder. The equivalence here permits arbitrary lattice increments.

[Compare by topic](../comparisons.html#n11.16)

## Setting and notation

- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- The supremum in time is taken inside the expectation. The statement does not assume that a maximizing time exists.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.PolymerComparisons.C4

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.StoppedMoments.C3
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem weakDisorder_iff_lintegral_iSup_lt_top : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d),
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  WeakDisorder p ν β hExp P ω x ↔ (∫⁻ ζ, ⨆ n : ℕ, W n ζ ∂P) < ∞
)
```

## Related results

- [Theorem 10.13 · A uniform moment bound of some order above one up to the L² boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_uniform_partition_moment_of_variance_mul_green_le_one.md) · Collision and entropy criteria
- [Theorem 10.3 · Weak disorder up to the second-moment boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.md) · Collision and entropy criteria
- [Theorem 12.1 · Weak disorder criterion via a uniform moment bound of order 1 < p < 2](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md) · Crossings and moments in weak disorder
- [Theorem 10.12 · Weak disorder from a uniform moment bound of order greater than one](../results/DirectedPolymer.weakDisorder_of_uniform_rpow_moment_bound.md) · Collision and entropy criteria
- [Theorem 12.2 · Weak disorder criterion via a uniform negative moment bound](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.md) · Crossings and moments in weak disorder
- [Theorem 11.15 · Comparison of normalized free energies by convex order](../results/DirectedPolymer.normalizedFreeEnergy_le_of_convexOrder.md) · Convex order and disorder phases
- [Definition 11.17 · Integrability exponent of the normalized partition function](../results/DirectedPolymer.partitionFunctionIntegrabilityExponent.md) · Convex order and disorder phases
- [Definition 1.3 · Normalized partition function with a free endpoint](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · Paths and partition functions

## Cite this result

[DP, Theorem 11.16] · `\cite[Theorem~11.16]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

### Citing the comparison

For the equivalence with integrability of the all-time supremum we use [DP, Theorem 11.16]. For the implication from weak disorder see Junk (2022, Theorem 1.1(i)).

~~~tex
For the equivalence with integrability of the all-time supremum we use~\cite[Theorem~11.16]{DirectedPolymer010}. For the implication from weak disorder see Junk~\cite[Theorem 1.1(i)]{Junk2022}.
~~~

[Paper and library BibTeX](../citations/theorem-11.16.bib)

## Mathematical sources

[Find Theorem 11.16 in the bibliography](../bibliography.html?q=11.16)

- [Stefan Junk · Theorem 1.1(i) (Jun22)](../bibliography.html#Jun22-r1)
- [Hubert Lacoin · §5.2, (5.7)–(5.8), p. 15, and Lemmas 5.1–5.2, p. 16 (Lac26)](../bibliography.html#Lac26-sb)

Junk proves the implication from weak disorder to an integrable maximum. For the reverse direction, an integrable bound on the entire martingale gives uniform integrability.

**Integrability of the maximum** · Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · Published text · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1)

Published version · Theorem 1.1(i), (3), p. 1089, Theorem 2.1(i), (8)–(9), pp. 1091–1092, and (16)–(19), pp. 1093–1094 · arXiv 2105.03107v1 · Theorem 1.1(i), (3), p. 2, Theorem 2.1(i), (8)–(9), p. 4, and (16)–(19), p. 5 · In print Theorem 1.1(i) no longer assumes an upper bound on disorder. The general martingale result already had this scope in the preprint.

Weak disorder gives an integrable all-time maximum. The converse follows by domination, uniform integrability and preservation of the mean. The library verifies the argument for arbitrary lattice increments at one admissible parameter.

**Comparison** · Hubert Lacoin · [The localization transition for the directed polymer in a random environment is smooth](https://doi.org/10.5802/pmihes.28) · [Publications Mathématiques de l’IHÉS, online first (2026), 1–27](https://doi.org/10.5802/pmihes.28) · [Article text](https://pmihes.centre-mersenne.org/item/10.5802/pmihes.28.pdf#page=16) · [arXiv 2505.13382v2](https://arxiv.org/pdf/2505.13382v2)

Published version · §5.2, (5.7)–(5.8), p. 15, and Lemmas 5.1–5.2, p. 16 · arXiv 2505.13382v2 · §5.2, (30)–(31) and Lemmas 5.1–5.2, pp. 16–17 · The equations were renumbered. The lemma numbers agree.

Lacoin compares integrable laws with the same mean by expectations of the excess above each threshold. Lemma 5.1 compares independent pairs for functions convex in each coordinate. Lemma 5.2 orders normalized site weights and finite partition functions as the nonnegative inverse temperature increases.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Lacoin · Junk (2020, 2022)**. Convex order and comparison of polymer laws. Lacoin, §5.2, (5.7)–(5.8), p. 15, and Lemmas 5.1–5.2, p. 16 · Junk (2020), Theorem 1 and Corollary 1, p. 99, and Corollary 2, p. 101 · Junk (2022), Theorem 1.1(i), p. 1089, and (8), p. 1091. Comparison from the recorded source review. Lacoin compares site weights. Junk compares walks by adding an independent walk. These are different ways to order partition functions. The criterion for an all-time maximum has separate hypotheses.

- Hubert Lacoin · [The localization transition for the directed polymer in a random environment is smooth](https://doi.org/10.5802/pmihes.28) · [Publications Mathématiques de l’IHÉS, online first (2026), 1–27](https://doi.org/10.5802/pmihes.28) · [arXiv 2505.13382v2](https://arxiv.org/pdf/2505.13382v2) · [Article text](https://pmihes.centre-mersenne.org/item/10.5802/pmihes.28.pdf) · [Passage](https://pmihes.centre-mersenne.org/item/10.5802/pmihes.28.pdf#page=16)

- Stefan Junk · [Comparison of partition functions in a space–time random environment](https://doi.org/10.1007/s10955-020-02566-4) · [Journal of Statistical Physics 181(1) (2020), 95–115](https://doi.org/10.1007/s10955-020-02566-4) · [arXiv 1811.03684v1](https://arxiv.org/pdf/1811.03684v1) · [Passage](https://doi.org/10.1007/s10955-020-02566-4)

- Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1) · [Passage](https://doi.org/10.1007/s00220-021-04259-9)

## Proof idea

In weak disorder the mean of the limiting partition function truncated at one is positive. The first-crossing estimate uses this mean to bound the tail of the supremum. Integrating the bound gives a finite expectation. Conversely, an integrable supremum dominates every term of the martingale, giving uniform integrability and hence weak disorder.

## Lean implementation

The implementation combines Mathlib convexity with local partition function and conditional expectation arguments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/comparisons.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.weakDisorder_iff_lintegral_iSup_lt_top.json)
