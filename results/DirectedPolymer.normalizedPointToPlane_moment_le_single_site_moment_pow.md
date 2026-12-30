# Theorem 12.11 · Finite-time moment bound from a single site

[Numbered index](../numbers.html#n12.11) · [DP, Theorem 12.11]

Reader’s guide · Crossings and moments in weak disorder · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.StoppedMoments.B3
#check DirectedPolymer.normalizedPointToPlane_moment_le_single_site_moment_pow
```

[Dependency map](../maps/DirectedPolymer.normalizedPointToPlane_moment_le_single_site_moment_pow.html) · [Text](../maps/DirectedPolymer.normalizedPointToPlane_moment_le_single_site_moment_pow.md) · [Data](../maps/DirectedPolymer.normalizedPointToPlane_moment_le_single_site_moment_pow.json)

## Mathematical statement

Use real order r ≥ 1 and finite exponential moments at β and rβ. For order r ≥ 1, the moment of the normalized partition function is bounded by the moment of one normalized site weight raised to the number of steps.

## Comparison with the literature

**Deduction**

Jensen’s inequality over paths and independence of the layers give a finite-duration bound. It can grow with the duration.

[Compare by topic](../comparisons.html#n12.11)

## Setting and notation

- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- The moment bound grows with duration. It is different from a bound uniform over all durations.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.StoppedMoments.B3

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.StoppedMoments.B3
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedPointToPlane_moment_le_single_site_moment_pow : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  (r : ℝ) (hr : 1 ≤ r)
  (hExpR : Integrable (fun y : ℝ => Real.exp ((r * β) * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d) (N : ℕ),
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  let M := ∫⁻ y, (ENNReal.ofReal (normalizedDisorderWeight ν β hExp y).val) ^ r ∂ν
  M < ∞ ∧ (∫⁻ ζ, (W N ζ) ^ r ∂P) ≤ M ^ N
)
```

## Related results

- [Theorem 12.1 · Weak disorder criterion via a uniform moment bound of order 1 < p < 2](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md) · Crossings and moments in weak disorder
- [Definition 4.7 · Variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeightVariance.md) · Second moments and convergence
- [Theorem 12.2 · Weak disorder criterion via a uniform negative moment bound](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.md) · Crossings and moments in weak disorder
- [Theorem 12.3 · First downward crossing criterion for a fixed negative moment](../results/DirectedPolymer.uniform_negative_moment_bound_iff_first_downcrossing_moment.md) · Crossings and moments in weak disorder

## Cite this result

[DP, Theorem 12.11] · `\cite[Theorem~12.11]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 12.11 in the bibliography](../bibliography.html?q=12.11)

- [Stefan Junk, Hubert Lacoin · Equations (3.12) and (3.24) (JL25)](../bibliography.html#JL25-r3)

Jensen’s inequality under the reference path law and independence between layers give the finite-duration estimate. Compare the conditional one-step estimate in Junk and Lacoin. The bound may grow with duration.

**Conditional moment estimate** · Stefan Junk, Hubert Lacoin · [The Tail Distribution of the Partition Function for Directed Polymers in the Weak Disorder Phase](https://doi.org/10.1007/s00220-025-05246-0) · [Communications in Mathematical Physics 406(3) (2025), article 48](https://doi.org/10.1007/s00220-025-05246-0) · Published text · [arXiv 2405.04335v3](https://arxiv.org/pdf/2405.04335v3)

Published version · Ratio (3.1), p. 12, and conditional Jensen estimate (3.12), p. 13 · arXiv 2405.04335v3 · (3.1), p. 11, and (3.12), p. 12 · The factor involving the crossing level in (3.12) comes from the previous value of the partition function. It is absent from the library’s estimate over a fixed duration.

The paper applies conditional Jensen at order twice the chosen power before crossing. The library applies Jensen to the path average at any real order at least one and uses independence across times. The resulting upper bound can grow with the duration.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Junk and Lacoin · Junk**. First crossings and positive moments. Junk and Lacoin (2025), (2.3), p. 3, Corollary 2.20(i), p. 11, (3.12), p. 13, and Remark 3.3, p. 16 · Junk (2022), Theorem 1.1(i)–(ii), p. 1089, (8)–(11), pp. 1091–1092, and (20), p. 1094. Comparison from the recorded source review. Junk’s martingale theorem gives an integrable maximum under the product assumption. Junk and Lacoin allow arbitrary independent identically distributed lattice increments and assume all nonnegative exponential moments of the disorder. The library bounds the stopped second moment directly and needs only the exponential moment at twice the inverse temperature.

- Stefan Junk, Hubert Lacoin · [The Tail Distribution of the Partition Function for Directed Polymers in the Weak Disorder Phase](https://doi.org/10.1007/s00220-025-05246-0) · [Communications in Mathematical Physics 406(3) (2025), article 48](https://doi.org/10.1007/s00220-025-05246-0) · [arXiv 2405.04335v3](https://arxiv.org/pdf/2405.04335v3) · [Passage](https://doi.org/10.1007/s00220-025-05246-0)

- Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1) · [Passage](https://doi.org/10.1007/s00220-021-04259-9)

## Proof idea

Write the normalized partition function as the reference walk average of the product of the site weights. Jensen’s inequality moves the power inside this average. Each arrival occurs at a different time, so independence factors the expectation into one identical moment per step.

## Lean implementation

The proof uses Jensen’s inequality for the reference walk and the site moment calculation along a fixed path.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/crossings.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedPointToPlane_moment_le_single_site_moment_pow.json)
