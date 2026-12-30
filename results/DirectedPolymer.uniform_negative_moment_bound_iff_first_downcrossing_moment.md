# Theorem 12.3 · First downward crossing criterion for a fixed negative moment

[Numbered index](../numbers.html#n12.3) · [DP, Theorem 12.3]

Reader’s guide · Crossings and moments in weak disorder · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.NegativeMoments.A3
#check DirectedPolymer.uniform_negative_moment_bound_iff_first_downcrossing_moment
```

[Dependency map](../maps/DirectedPolymer.uniform_negative_moment_bound_iff_first_downcrossing_moment.html) · [Text](../maps/DirectedPolymer.uniform_negative_moment_bound_iff_first_downcrossing_moment.md) · [Data](../maps/DirectedPolymer.uniform_negative_moment_bound_iff_first_downcrossing_moment.json)

## Mathematical statement

**Assumptions**

Fix a positive real number r, the increment law, the disorder law and an admissible β. A separate negative moment assumption on one weight is unnecessary.

Fix r > 0. For A > 1 let H_A be the reciprocal of W at the first positive time when W ≤ 1/A, with value zero if there is no crossing. A uniform bound over all durations on the negative moment of order −r of the normalized partition function is equivalent to E[H_A^r] < 1 for some A. It is also equivalent to E[H_A^r] tending to zero as A increases to infinity.

## Comparison with the literature

**Different hypotheses or conclusions**

Junk’s stopping argument motivates the criterion. It retains the actual reciprocal at the first crossing and concerns a prescribed negative order, without a separate negative moment hypothesis at one site.

[Compare by topic](../comparisons.html#n12.3)

## Setting and notation

- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- Time zero is allowed in the uniform bound. If the limit is zero, its reciprocal is taken to be infinite.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.NegativeMoments.A3

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.NegativeMoments.A3
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem uniform_negative_moment_bound_iff_first_downcrossing_moment : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
  (r : ℝ) (hr : 0 < r),
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  ((⨆ n : ℕ, ∫⁻ ζ, (W n ζ) ^ (-r) ∂P) < ∞ ↔
    ∃ A : ℝ, 1 < A ∧ (∫⁻ ζ, (valueAtFirstCrossing (fun n η => (W n η)⁻¹) (ENNReal.ofReal A) ζ) ^ r ∂P) < 1) ∧
  ((⨆ n : ℕ, ∫⁻ ζ, (W n ζ) ^ (-r) ∂P) < ∞ ↔
    Tendsto (fun A : ℝ => (∫⁻ ζ, (valueAtFirstCrossing (fun n η => (W n η)⁻¹) (ENNReal.ofReal A) ζ) ^ r ∂P)) atTop (𝓝 0))
)
```

## Related results

- [Theorem 10.13 · A uniform moment bound of some order above one up to the L² boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_uniform_partition_moment_of_variance_mul_green_le_one.md) · Collision and entropy criteria
- [Theorem 10.3 · Weak disorder up to the second-moment boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.md) · Collision and entropy criteria
- [Theorem 12.1 · Weak disorder criterion via a uniform moment bound of order 1 < p < 2](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md) · Crossings and moments in weak disorder
- [Theorem 10.12 · Weak disorder from a uniform moment bound of order greater than one](../results/DirectedPolymer.weakDisorder_of_uniform_rpow_moment_bound.md) · Collision and entropy criteria
- [Theorem 11.16 · Weak disorder and integrability of the all-time supremum of Wₙ](../results/DirectedPolymer.weakDisorder_iff_lintegral_iSup_lt_top.md) · Convex order and disorder phases
- [Theorem 12.2 · Weak disorder criterion via a uniform negative moment bound](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.md) · Crossings and moments in weak disorder
- [Theorem 12.12 · Monotone convergence of negative moments](../results/DirectedPolymer.normalizedPointToPlane_negative_moment_limit_and_supremum.md) · Crossings and moments in weak disorder

## Cite this result

[DP, Theorem 12.3] · `\cite[Theorem~12.3]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 12.3 in the bibliography](../bibliography.html?q=12.3)

- [Ryoki Fukushima, Stefan Junk · Theorem 2.1 and Remark 2.3 (FJ23)](../bibliography.html#FJ23-r1)
- [Stefan Junk · Theorem 1.1(iii), (6), p. 1090, Theorem 2.1(iv), (8), (13)–(14), pp. 1091–1092, and proof p. 1095 (Jun22)](../bibliography.html#Jun22-se)

Junk’s stopping argument motivates this criterion at a fixed order. The proof retains the actual reciprocal at the first hit and uses induction on the remaining duration. The criterion itself requires no separate negative moment of a site weight.

**Negative moment comparison** · Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · Published text · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1)

Published version · Theorem 1.1(iii), (6), p. 1090, Theorem 2.1(iv), (8), (13)–(14), pp. 1091–1092, and proof p. 1095 · arXiv 2105.03107v1 · Theorem 1.1(ii), (6), p. 3, Theorem 2.1(iv), (8), (13)–(14), p. 4, and proof p. 6 · The negative moment implication moves from (ii) to (iii) in Theorem 1.1. The martingale version remains Theorem 2.1(iv).

Junk uses a lower bound on successive ratios to control the reciprocal at the first downward crossing. The library retains its actual value and treats a fixed order using shorter durations and conditional Jensen. No separate one-site negative moment is assumed.

**Negative tail comparison** · Ryoki Fukushima, Stefan Junk · [Moment characterization of the weak disorder phase for directed polymers in a class of unbounded environments](https://doi.org/10.1214/23-ecp545) · [Electronic Communications in Probability 28 (2023), paper 41, 1–9](https://doi.org/10.1214/23-ecp545) · Published text · [arXiv 2303.01918v1](https://arxiv.org/pdf/2303.01918v1)

Published version · (1.1), p. 1, Condition 1, (2.1), Theorem 2.1 and Remark 2.3, p. 2, and Lemma 3.1(i), p. 3 · arXiv 2303.01918v1 · (1.1), p. 1, Condition 1, (2.1), Theorem 2.1 and Remark 2.3, p. 2 · In (2.1) the journal uses twice the inverse temperature in both exponents. The preprint uses the inverse temperature itself. Remark 2.3 remains a suggestion about the negative tail.

The remark suggests a sufficient tail condition for some negative moment. The fixed-order equivalence here uses the reciprocal at the first downward crossing, including any overshoot. It needs no separate negative moment assumption on one site.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Junk · Fukushima and Junk**. Stopping and negative moments. Junk, Theorem 1.1(iii), p. 1090, Theorem 2.1(iv), pp. 1091–1092, and proof p. 1095 · Fukushima and Junk, Theorem 2.1 and Remark 2.3, p. 2. Comparison from the recorded source review. Theorem 2.1 of Fukushima and Junk concerns positive powers. Remark 2.3 suggests how to obtain some negative moment. The library’s fixed-order criterion uses the actual value at the first downward crossing. Separate arguments give the maximal and limit formulas.

- Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1) · [Passage](https://doi.org/10.1007/s00220-021-04259-9)

- Ryoki Fukushima, Stefan Junk · [Moment characterization of the weak disorder phase for directed polymers in a class of unbounded environments](https://doi.org/10.1214/23-ecp545) · [Electronic Communications in Probability 28 (2023), paper 41, 1–9](https://doi.org/10.1214/23-ecp545) · [arXiv 2303.01918v1](https://arxiv.org/pdf/2303.01918v1) · [Passage](https://doi.org/10.1214/23-ecp545)

## Proof idea

Split according to the first crossing of the reciprocal level. Before a crossing the reciprocal is bounded by the level. After a crossing, conditional Jensen’s inequality and a restart bound the remaining contribution by the largest moment over shorter durations times the moment of the actual crossing value. If the latter is less than one, induction gives a uniform bound. Conversely, the uniform bound gives a finite negative moment of the limit. The integral of the limiting negative power over the crossing event bounds the crossing moment. These events shrink to a null set as the level grows, so the integral tends to zero.

## Lean implementation

The library uses its own restart, conditional expectation and tail integral calculations.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/crossings.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.uniform_negative_moment_bound_iff_first_downcrossing_moment.json)
