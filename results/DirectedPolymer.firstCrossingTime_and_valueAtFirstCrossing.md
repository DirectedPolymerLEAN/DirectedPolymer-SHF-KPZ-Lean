# Theorem 12.6 · Characterization of the first crossing time

[Numbered index](../numbers.html#n12.6) · [DP, Theorem 12.6]

Reader’s guide · Crossings and moments in weak disorder · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.FirstCrossings.A1
#check DirectedPolymer.firstCrossingTime_and_valueAtFirstCrossing
```

[Dependency map](../maps/DirectedPolymer.firstCrossingTime_and_valueAtFirstCrossing.html) · [Text](../maps/DirectedPolymer.firstCrossingTime_and_valueAtFirstCrossing.md) · [Data](../maps/DirectedPolymer.firstCrossingTime_and_valueAtFirstCrossing.json)

## Mathematical statement

**Assumptions**

Use the discrete process and level in the declaration.

A finite time is the first crossing exactly when it is positive, the threshold is reached there and every earlier positive time is below it. On this event the crossing value equals the process at that time.

## Comparison with the literature

**Choice of convention**

The first crossing includes equality at a positive time. If there is no hit, the time is infinite and the recorded value is zero.

[Compare by topic](../comparisons.html#n12.6)

## Setting and notation

- The level is reached at the first positive time when the process is at least the specified threshold.

## Scope

- The time can be infinite. The crossing value is assigned zero in that case.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.StoppedMoments.B1

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.FirstCrossings.A1
import DirectedPolymer.Frozen.FirstCrossings.A2
import DirectedPolymer.Frozen.FirstCrossings.A3
import DirectedPolymer.Frozen.NegativeMoments.B3
import DirectedPolymer.Frozen.NegativeMoments.B4
import DirectedPolymer.Frozen.NegativeMoments.A3
import DirectedPolymer.Frozen.NegativeMomentsAndCollisions.A4
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem firstCrossingTime_and_valueAtFirstCrossing : (
∀ {Ω : Type u} (W : ℕ → Ω → ℝ≥0∞) (A : ℝ≥0∞) (ζ : Ω),
  let τ := firstCrossingTime W A
  let H := valueAtFirstCrossing W A
  (∀ n : ℕ, τ ζ = (n : WithTop ℕ) ↔
    1 ≤ n ∧ A ≤ W n ζ ∧ ∀ k : ℕ, 1 ≤ k → k < n → W k ζ < A) ∧
  (τ ζ = ⊤ ↔ ∀ n : ℕ, 1 ≤ n → W n ζ < A) ∧
  (τ ζ = ⊤ → H ζ = 0) ∧
  (∀ n : ℕ, τ ζ = (n : WithTop ℕ) → H ζ = W n ζ)
)
```

## Related results

- [Definition 12.5 · Value at the first crossing](../results/DirectedPolymer.valueAtFirstCrossing.md) · Crossings and moments in weak disorder
- [Theorem 12.7 · The first crossing is a stopping time](../results/DirectedPolymer.isStoppingTime_firstCrossingTime_normalizedPointToPlane.md) · Crossings and moments in weak disorder
- [Theorem 12.1 · Weak disorder criterion via a uniform moment bound of order 1 < p < 2](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md) · Crossings and moments in weak disorder
- [Theorem 12.2 · Weak disorder criterion via a uniform negative moment bound](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.md) · Crossings and moments in weak disorder
- [Theorem 12.3 · First downward crossing criterion for a fixed negative moment](../results/DirectedPolymer.uniform_negative_moment_bound_iff_first_downcrossing_moment.md) · Crossings and moments in weak disorder

## Cite this result

[DP, Theorem 12.6] · `\cite[Theorem~12.6]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 12.6 in the bibliography](../bibliography.html?q=12.6)

- [Stefan Junk · Theorem 2.1, condition (8) and the stopping argument (Jun22)](../bibliography.html#Jun22-r4)
- [Stefan Junk, Hubert Lacoin · §2.3, definition before (2.11), p. 5 (JL25)](../bibliography.html#JL25-sc)

A crossing includes equality at a positive time. Its value can exceed the level. If the process never crosses, the time is infinite and the recorded value is zero.

**First upward crossing** · Stefan Junk, Hubert Lacoin · [The Tail Distribution of the Partition Function for Directed Polymers in the Weak Disorder Phase](https://doi.org/10.1007/s00220-025-05246-0) · [Communications in Mathematical Physics 406(3) (2025), article 48](https://doi.org/10.1007/s00220-025-05246-0) · Published text · [arXiv 2405.04335v3](https://arxiv.org/pdf/2405.04335v3)

Published version · §2.3, definition before (2.11), p. 5 · arXiv 2405.04335v3 · §2.3, definition before (2.11), p. 4 · Both versions count equality. Junk (2022) uses a strict upward crossing in the separate martingale argument.

The characterization follows by taking the least positive index with value at least the threshold. A tie at an earlier positive time already counts as a crossing.

**First upward crossing** · Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · Published text · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1)

Published version · Proof of Theorem 2.1(i)–(ii), (16)–(18) and (20), pp. 1093–1094 · arXiv 2105.03107v1 · Proof of Theorem 2.1(i)–(ii), (16)–(18) and (20), pp. 5–6 · Junk uses strict upward crossing. Equality counts as a hit here.

The library states the first-hit characterization and its complementary event for any nonnegative extended process, including equality at the threshold.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Junk and Lacoin · Junk**. First crossings and positive moments. Junk and Lacoin (2025), (2.3), p. 3, Corollary 2.20(i), p. 11, (3.12), p. 13, and Remark 3.3, p. 16 · Junk (2022), Theorem 1.1(i)–(ii), p. 1089, (8)–(11), pp. 1091–1092, and (20), p. 1094. Comparison from the recorded source review. Junk’s martingale theorem gives an integrable maximum under the product assumption. Junk and Lacoin allow arbitrary independent identically distributed lattice increments and assume all nonnegative exponential moments of the disorder. The library bounds the stopped second moment directly and needs only the exponential moment at twice the inverse temperature.

- Stefan Junk, Hubert Lacoin · [The Tail Distribution of the Partition Function for Directed Polymers in the Weak Disorder Phase](https://doi.org/10.1007/s00220-025-05246-0) · [Communications in Mathematical Physics 406(3) (2025), article 48](https://doi.org/10.1007/s00220-025-05246-0) · [arXiv 2405.04335v3](https://arxiv.org/pdf/2405.04335v3) · [Passage](https://doi.org/10.1007/s00220-025-05246-0)

- Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1) · [Passage](https://doi.org/10.1007/s00220-021-04259-9)

## Proof idea

By definition the first crossing is the least positive time at which the process reaches the threshold. This is equivalent to reaching it then and staying strictly below it at all earlier positive times. On that event the crossing value is the value at the specified time. If the process never reaches the threshold at a positive time, the crossing time is infinite and the crossing value is zero.

## Lean implementation

The local proof uses first crossings and the partition function comparison estimates.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/crossings.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.firstCrossingTime_and_valueAtFirstCrossing.json)
