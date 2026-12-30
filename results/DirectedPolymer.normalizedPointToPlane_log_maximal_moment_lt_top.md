# Theorem 12.14 · Positive moments of the supremum of |log Wₙ|

[Numbered index](../numbers.html#n12.14) · [DP, Theorem 12.14]

Reader’s guide · Crossings and moments in weak disorder · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.NegativeMoments.B3
#check DirectedPolymer.normalizedPointToPlane_log_maximal_moment_lt_top
```

[Dependency map](../maps/DirectedPolymer.normalizedPointToPlane_log_maximal_moment_lt_top.html) · [Text](../maps/DirectedPolymer.normalizedPointToPlane_log_maximal_moment_lt_top.md) · [Data](../maps/DirectedPolymer.normalizedPointToPlane_log_maximal_moment_lt_top.json)

## Mathematical statement

**Assumptions**

Use the given walk law, an independent environment of common law ν and an admissible β. Fix the starting site unless the bound explicitly ranges over starts. Require a finite negative moment of W∞.

One finite negative moment of the limit gives moments of every positive order for the supremum of the absolute logarithm.

## Comparison with the literature

**Deduction**

One finite negative moment of the limit suffices for the logarithmic estimate at every positive order. The order for the logarithm is unrestricted by the negative order.

[Compare by topic](../comparisons.html#n12.14)

## Setting and notation

- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- The logarithmic moment may have any positive order, independently of the negative moment assumed for the limit of the normalized partition function.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.NegativeMoments.B3

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.NegativeMoments.B3
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedPointToPlane_log_maximal_moment_lt_top : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
  (r : ℝ) (hr : 0 < r) (q : ℝ) (hq : 0 < q),
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  let Wlim := fun ζ => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
    (fun j => ω j ζ) x
  let logW := fun n ζ => Real.log (W n ζ).toReal
  (∫⁻ ζ, (Wlim ζ) ^ (-r) ∂P) < ∞ →
    (∫⁻ ζ, (⨆ n : ℕ, ENNReal.ofReal |logW n ζ|) ^ q ∂P) < ∞
)
```

## Related results

- [Theorem 12.15 · Almost sure and Lᵖ convergence of log Wₙ for every p > 0](../results/DirectedPolymer.normalizedPointToPlane_log_tendsto_Lp.md) · Crossings and moments in weak disorder
- [Theorem 12.1 · Weak disorder criterion via a uniform moment bound of order 1 < p < 2](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md) · Crossings and moments in weak disorder
- [Theorem 12.2 · Weak disorder criterion via a uniform negative moment bound](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.md) · Crossings and moments in weak disorder
- [Theorem 12.3 · First downward crossing criterion for a fixed negative moment](../results/DirectedPolymer.uniform_negative_moment_bound_iff_first_downcrossing_moment.md) · Crossings and moments in weak disorder

## Cite this result

[DP, Theorem 12.14] · `\cite[Theorem~12.14]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 12.14 in the bibliography](../bibliography.html?q=12.14)

- [Ryoki Fukushima, Stefan Junk · (1.1), p. 1, Condition 1, (2.1), Theorem 2.1 and Remark 2.3, p. 2, and Lemma 3.1(i), p. 3 (FJ23)](../bibliography.html#FJ23-sa)
- [Stefan Junk · Theorem 1.1(iii), (6), p. 1090, Theorem 2.1(iv), (8), (13)–(14), pp. 1091–1092, and proof p. 1095 (Jun22)](../bibliography.html#Jun22-se)

Junk proves a negative moment estimate for disorder bounded below. Fukushima and Junk discuss a condition on the negative tail. The limit, maximal inequality and logarithmic estimates here use separate martingale arguments.

**Negative moment comparison** · Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · Published text · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1)

Published version · Theorem 1.1(iii), (6), p. 1090, Theorem 2.1(iv), (8), (13)–(14), pp. 1091–1092, and proof p. 1095 · arXiv 2105.03107v1 · Theorem 1.1(ii), (6), p. 3, Theorem 2.1(iv), (8), (13)–(14), p. 4, and proof p. 6 · The negative moment implication moves from (ii) to (iii) in Theorem 1.1. The martingale version remains Theorem 2.1(iv).

A finite negative moment of the limit is assumed. The library uses lower and upper tail bounds to control every positive power of the maximum absolute logarithm. This is a further argument.

**Negative tail comparison** · Ryoki Fukushima, Stefan Junk · [Moment characterization of the weak disorder phase for directed polymers in a class of unbounded environments](https://doi.org/10.1214/23-ecp545) · [Electronic Communications in Probability 28 (2023), paper 41, 1–9](https://doi.org/10.1214/23-ecp545) · Published text · [arXiv 2303.01918v1](https://arxiv.org/pdf/2303.01918v1)

Published version · (1.1), p. 1, Condition 1, (2.1), Theorem 2.1 and Remark 2.3, p. 2, and Lemma 3.1(i), p. 3 · arXiv 2303.01918v1 · (1.1), p. 1, Condition 1, (2.1), Theorem 2.1 and Remark 2.3, p. 2 · In (2.1) the journal uses twice the inverse temperature in both exponents. The preprint uses the inverse temperature itself. Remark 2.3 remains a suggestion about the negative tail.

The remark concerns small values of the partition function. The logarithmic maximum also requires control of large values. With one finite negative moment of the limit the library obtains every positive moment of the supremum of the absolute logarithm.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Junk · Fukushima and Junk**. Stopping and negative moments. Junk, Theorem 1.1(iii), p. 1090, Theorem 2.1(iv), pp. 1091–1092, and proof p. 1095 · Fukushima and Junk, Theorem 2.1 and Remark 2.3, p. 2. Comparison from the recorded source review. Theorem 2.1 of Fukushima and Junk concerns positive powers. Remark 2.3 suggests how to obtain some negative moment. The library’s fixed-order criterion uses the actual value at the first downward crossing. Separate arguments give the maximal and limit formulas.

- Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1) · [Passage](https://doi.org/10.1007/s00220-021-04259-9)

- Ryoki Fukushima, Stefan Junk · [Moment characterization of the weak disorder phase for directed polymers in a class of unbounded environments](https://doi.org/10.1214/23-ecp545) · [Electronic Communications in Probability 28 (2023), paper 41, 1–9](https://doi.org/10.1214/23-ecp545) · [arXiv 2303.01918v1](https://arxiv.org/pdf/2303.01918v1) · [Passage](https://doi.org/10.1214/23-ecp545)

## Proof idea

A large absolute logarithm requires either a very large partition function or a very small one. The martingale crossing bound controls the upper tail, and the negative moment of the limit controls the lower tail. Both bounds decay exponentially in the logarithmic threshold. Integrating them gives every positive moment of the supremum.

## Lean implementation

The library combines its maximal inequalities with the tail integral formula.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/crossings.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedPointToPlane_log_maximal_moment_lt_top.json)
