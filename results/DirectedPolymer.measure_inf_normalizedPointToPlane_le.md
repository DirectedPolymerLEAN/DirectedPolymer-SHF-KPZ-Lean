# Theorem 12.13 · Lower tail of the all-time infimum of the normalized partition function

[Numbered index](../numbers.html#n12.13) · [DP, Theorem 12.13]

Reader’s guide · Crossings and moments in weak disorder · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.NegativeMoments.B2
#check DirectedPolymer.measure_inf_normalizedPointToPlane_le
```

[Dependency map](../maps/DirectedPolymer.measure_inf_normalizedPointToPlane_le.html) · [Text](../maps/DirectedPolymer.measure_inf_normalizedPointToPlane_le.md) · [Data](../maps/DirectedPolymer.measure_inf_normalizedPointToPlane_le.json)

## Mathematical statement

**Assumptions**

Use the given walk law, an independent environment of common law ν and an admissible β. Fix the starting site unless the bound explicitly ranges over starts. Fix a real number r > 0.

For r > 0 and u > 0, the probability that the infimum of W_n over all durations is at most u is bounded by u^r times the negative moment E[W∞^(−r)].

## Comparison with the literature

**Deduction**

These martingale estimates relate negative moments of the limit to the finite-duration variables. Proving that a negative moment exists is a separate question.

[Compare by topic](../comparisons.html#n12.13)

## Setting and notation

- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- Time zero is allowed in the uniform bound. If the limit is zero, its reciprocal is taken to be infinite.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.NegativeMoments.B2

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.NegativeMoments.B2
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem measure_inf_normalizedPointToPlane_le : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
  (r : ℝ) (hr : 0 < r) (u : ℝ) (hu : 0 < u),
  let W := fun n : ℕ => fun ζ => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) 0 n (Nat.zero_le n) x
  let Wlim := fun ζ => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
    (fun j => ω j ζ) x
  P {ζ | (⨅ n : ℕ, W n ζ) ≤ ENNReal.ofReal u} ≤
    (ENNReal.ofReal u) ^ r * (∫⁻ ζ, (Wlim ζ) ^ (-r) ∂P)
)
```

## Related results

- [Theorem 12.12 · Monotone convergence of negative moments](../results/DirectedPolymer.normalizedPointToPlane_negative_moment_limit_and_supremum.md) · Crossings and moments in weak disorder
- [Theorem 12.1 · Weak disorder criterion via a uniform moment bound of order 1 < p < 2](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md) · Crossings and moments in weak disorder
- [Theorem 12.2 · Weak disorder criterion via a uniform negative moment bound](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.md) · Crossings and moments in weak disorder
- [Theorem 12.3 · First downward crossing criterion for a fixed negative moment](../results/DirectedPolymer.uniform_negative_moment_bound_iff_first_downcrossing_moment.md) · Crossings and moments in weak disorder

## Cite this result

[DP, Theorem 12.13] · `\cite[Theorem~12.13]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 12.13 in the bibliography](../bibliography.html?q=12.13)

- [Ryoki Fukushima, Stefan Junk · (1.1), p. 1, Condition 1, (2.1), Theorem 2.1 and Remark 2.3, p. 2, and Lemma 3.1(i), p. 3 (FJ23)](../bibliography.html#FJ23-sa)
- [Stefan Junk · Theorem 1.1(iii), (6), p. 1090, Theorem 2.1(iv), (8), (13)–(14), pp. 1091–1092, and proof p. 1095 (Jun22)](../bibliography.html#Jun22-se)

Junk proves a negative moment estimate for disorder bounded below. Fukushima and Junk discuss a condition on the negative tail. The limit, maximal inequality and logarithmic estimates here use separate martingale arguments.

**Negative moment comparison** · Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · Published text · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1)

Published version · Theorem 1.1(iii), (6), p. 1090, Theorem 2.1(iv), (8), (13)–(14), pp. 1091–1092, and proof p. 1095 · arXiv 2105.03107v1 · Theorem 1.1(ii), (6), p. 3, Theorem 2.1(iv), (8), (13)–(14), p. 4, and proof p. 6 · The negative moment implication moves from (ii) to (iii) in Theorem 1.1. The martingale version remains Theorem 2.1(iv).

Junk uses a maximal estimate in the openness argument on p. 1095. The library bounds the lower tail of the infimum directly by the corresponding negative moment of the limit. It includes equality at the level.

**Negative tail comparison** · Ryoki Fukushima, Stefan Junk · [Moment characterization of the weak disorder phase for directed polymers in a class of unbounded environments](https://doi.org/10.1214/23-ecp545) · [Electronic Communications in Probability 28 (2023), paper 41, 1–9](https://doi.org/10.1214/23-ecp545) · Published text · [arXiv 2303.01918v1](https://arxiv.org/pdf/2303.01918v1)

Published version · (1.1), p. 1, Condition 1, (2.1), Theorem 2.1 and Remark 2.3, p. 2, and Lemma 3.1(i), p. 3 · arXiv 2303.01918v1 · (1.1), p. 1, Condition 1, (2.1), Theorem 2.1 and Remark 2.3, p. 2 · In (2.1) the journal uses twice the inverse temperature in both exponents. The preprint uses the inverse temperature itself. Remark 2.3 remains a suggestion about the negative tail.

The remark concerns existence of a negative moment. The library bounds the probability of a small infimum over all durations using a negative moment of the limit, including equality at the threshold.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Junk · Fukushima and Junk**. Stopping and negative moments. Junk, Theorem 1.1(iii), p. 1090, Theorem 2.1(iv), pp. 1091–1092, and proof p. 1095 · Fukushima and Junk, Theorem 2.1 and Remark 2.3, p. 2. Comparison from the recorded source review. Theorem 2.1 of Fukushima and Junk concerns positive powers. Remark 2.3 suggests how to obtain some negative moment. The library’s fixed-order criterion uses the actual value at the first downward crossing. Separate arguments give the maximal and limit formulas.

- Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1) · [Passage](https://doi.org/10.1007/s00220-021-04259-9)

- Ryoki Fukushima, Stefan Junk · [Moment characterization of the weak disorder phase for directed polymers in a class of unbounded environments](https://doi.org/10.1214/23-ecp545) · [Electronic Communications in Probability 28 (2023), paper 41, 1–9](https://doi.org/10.1214/23-ecp545) · [arXiv 2303.01918v1](https://arxiv.org/pdf/2303.01918v1) · [Passage](https://doi.org/10.1214/23-ecp545)

## Proof idea

Choose a level slightly above u. If the infimum is at most u, the process must reach or fall below this higher level. Split the event according to the first such time and bound the negative moment on each part by the corresponding integral for the limit. Sum over the disjoint events and let the higher level decrease to u.

## Lean implementation

The proof uses the library’s conditional negative moment bound and a first-hit argument.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/crossings.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.measure_inf_normalizedPointToPlane_le.json)
