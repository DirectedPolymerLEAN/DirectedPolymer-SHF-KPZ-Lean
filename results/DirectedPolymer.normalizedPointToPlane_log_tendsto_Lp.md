# Theorem 12.15 · Almost sure and Lᵖ convergence of log Wₙ for every p > 0

[Numbered index](../numbers.html#n12.15) · [DP, Theorem 12.15]

Reader’s guide · Crossings and moments in weak disorder · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.NegativeMoments.B4
#check DirectedPolymer.normalizedPointToPlane_log_tendsto_Lp
```

[Dependency map](../maps/DirectedPolymer.normalizedPointToPlane_log_tendsto_Lp.html) · [Text](../maps/DirectedPolymer.normalizedPointToPlane_log_tendsto_Lp.md) · [Data](../maps/DirectedPolymer.normalizedPointToPlane_log_tendsto_Lp.json)

## Mathematical statement

**Assumptions**

Use the given walk law, an independent environment of common law ν and an admissible β. Fix the starting site unless the bound explicitly ranges over starts. Require a finite negative moment of W∞.

Suppose W∞ has a finite negative moment. As n tends to infinity, log Wₙ converges to log W∞ almost surely and in Lᵖ for every p > 0.

## Comparison with the literature

**Deduction**

One finite negative moment of the limit suffices for the logarithmic estimate at every positive order. The order for the logarithm is unrestricted by the negative order.

[Compare by topic](../comparisons.html#n12.15)

## Setting and notation

- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- The logarithmic moment may have any positive order, independently of the negative moment assumed for the limit of the normalized partition function.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.NegativeMoments.B4

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.NegativeMoments.B4
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedPointToPlane_log_tendsto_Lp : (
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
  let logWlim := fun ζ => Real.log (Wlim ζ).toReal
  (∫⁻ ζ, (Wlim ζ) ^ (-r) ∂P) < ∞ →
    (∀ n, MemLp (logW n) (ENNReal.ofReal q) P) ∧
    MemLp logWlim (ENNReal.ofReal q) P ∧
    (∀ᵐ ζ ∂P, Tendsto (fun n => logW n ζ) atTop (𝓝 (logWlim ζ))) ∧
    Tendsto (fun n => eLpNorm (logW n - logWlim) (ENNReal.ofReal q) P) atTop (𝓝 0)
)
```

## Related results

- [Theorem 12.14 · Positive moments of the supremum of |log Wₙ|](../results/DirectedPolymer.normalizedPointToPlane_log_maximal_moment_lt_top.md) · Crossings and moments in weak disorder
- [Theorem 12.1 · Weak disorder criterion via a uniform moment bound of order 1 < p < 2](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md) · Crossings and moments in weak disorder
- [Theorem 12.2 · Weak disorder criterion via a uniform negative moment bound](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.md) · Crossings and moments in weak disorder
- [Theorem 12.3 · First downward crossing criterion for a fixed negative moment](../results/DirectedPolymer.uniform_negative_moment_bound_iff_first_downcrossing_moment.md) · Crossings and moments in weak disorder

## Cite this result

[DP, Theorem 12.15] · `\cite[Theorem~12.15]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 12.15 in the bibliography](../bibliography.html?q=12.15)

- [Ryoki Fukushima, Stefan Junk · (1.1), p. 1, Condition 1, (2.1), Theorem 2.1 and Remark 2.3, p. 2, and Lemma 3.1(i), p. 3 (FJ23)](../bibliography.html#FJ23-sa)
- [Stefan Junk · Theorem 1.1(iii), (6), p. 1090, Theorem 2.1(iv), (8), (13)–(14), pp. 1091–1092, and proof p. 1095 (Jun22)](../bibliography.html#Jun22-se)

Junk proves a negative moment estimate for disorder bounded below. Fukushima and Junk discuss a condition on the negative tail. The limit, maximal inequality and logarithmic estimates here use separate martingale arguments.

**Negative moment comparison** · Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · Published text · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1)

Published version · Theorem 1.1(iii), (6), p. 1090, Theorem 2.1(iv), (8), (13)–(14), pp. 1091–1092, and proof p. 1095 · arXiv 2105.03107v1 · Theorem 1.1(ii), (6), p. 3, Theorem 2.1(iv), (8), (13)–(14), p. 4, and proof p. 6 · The negative moment implication moves from (ii) to (iii) in Theorem 1.1. The martingale version remains Theorem 2.1(iv).

The library combines almost sure convergence with the maximal logarithmic bound to obtain convergence in Lᵖ for every finite p > 0. This conclusion needs only one negative moment of the limit.

**Negative tail comparison** · Ryoki Fukushima, Stefan Junk · [Moment characterization of the weak disorder phase for directed polymers in a class of unbounded environments](https://doi.org/10.1214/23-ecp545) · [Electronic Communications in Probability 28 (2023), paper 41, 1–9](https://doi.org/10.1214/23-ecp545) · Published text · [arXiv 2303.01918v1](https://arxiv.org/pdf/2303.01918v1)

Published version · (1.1), p. 1, Condition 1, (2.1), Theorem 2.1 and Remark 2.3, p. 2, and Lemma 3.1(i), p. 3 · arXiv 2303.01918v1 · (1.1), p. 1, Condition 1, (2.1), Theorem 2.1 and Remark 2.3, p. 2 · In (2.1) the journal uses twice the inverse temperature in both exponents. The preprint uses the inverse temperature itself. Remark 2.3 remains a suggestion about the negative tail.

The remark concerns existence of a negative moment. For the limit of logarithms the library uses a finite negative moment of the limit, almost sure convergence and integrable domination for each positive power.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Junk · Fukushima and Junk**. Stopping and negative moments. Junk, Theorem 1.1(iii), p. 1090, Theorem 2.1(iv), pp. 1091–1092, and proof p. 1095 · Fukushima and Junk, Theorem 2.1 and Remark 2.3, p. 2. Comparison from the recorded source review. Theorem 2.1 of Fukushima and Junk concerns positive powers. Remark 2.3 suggests how to obtain some negative moment. The library’s fixed-order criterion uses the actual value at the first downward crossing. Separate arguments give the maximal and limit formulas.

- Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1) · [Passage](https://doi.org/10.1007/s00220-021-04259-9)

- Ryoki Fukushima, Stefan Junk · [Moment characterization of the weak disorder phase for directed polymers in a class of unbounded environments](https://doi.org/10.1214/23-ecp545) · [Electronic Communications in Probability 28 (2023), paper 41, 1–9](https://doi.org/10.1214/23-ecp545) · [arXiv 2303.01918v1](https://arxiv.org/pdf/2303.01918v1) · [Passage](https://doi.org/10.1214/23-ecp545)

## Proof idea

The finite negative moment makes the limiting partition function positive almost surely. Continuity of the logarithm gives almost sure convergence. For each positive order the corresponding power of the supremum of the absolute logarithms is integrable and also bounds the power of the absolute limiting logarithm. Dominated convergence therefore makes the mean of that power of the absolute difference tend to zero.

## Lean implementation

The library uses its bound for the maximal absolute logarithm and dominated convergence.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/crossings.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedPointToPlane_log_tendsto_Lp.json)
