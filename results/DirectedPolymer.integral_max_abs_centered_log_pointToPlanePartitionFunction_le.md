# Theorem 4.26 · Expected maximum of absolute centered log partition functions

[Numbered index](../numbers.html#n4.26) · [DP, Theorem 4.26]

Reader’s guide · Second moments and convergence · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.L2AndConcentration
#check DirectedPolymer.integral_max_abs_centered_log_pointToPlanePartitionFunction_le
```

[Dependency map](../maps/DirectedPolymer.integral_max_abs_centered_log_pointToPlanePartitionFunction_le.html) · [Text](../maps/DirectedPolymer.integral_max_abs_centered_log_pointToPlanePartitionFunction_le.md) · [Data](../maps/DirectedPolymer.integral_max_abs_centered_log_pointToPlanePartitionFunction_le.json)

## Mathematical statement

Take 0 < s ≤ 1 with E[exp(−sβω)] finite. Use K ≥ 1 intervals of lengths at most L in this field, with arbitrary starting sites. Let Xᵢ denote the corresponding centered logs. The logs and the maximum are integrable. For 0 < a ≤ s/2, E[maxᵢ |Xᵢ|] ≤ log(2K)/a + C L a.

## Comparison with the literature

**Deduction · Manuscript comparison**

Summing exponential moment bounds controls the finite maximum without requiring independence among the logarithms.

**Outstanding reference question**

- Check the numbering and pages against the posted arXiv version when it appears.

[Compare by topic](../comparisons.html#n4.26)

## Setting and notation

- The walk has independent increments with common law p on the integer lattice in dimension d ≥ 1.
- The disorder variables at distinct space-time sites are independent with common probability law ν. Expectations of functions of the field use its probability law P.
- For real β assume E[exp(βω)] is finite at a single site. Define λ(β) = log E[exp(βω)], Y = exp(βω − λ(β)) and σ(β)² = E[(Y − 1)²], allowing infinite variance.
- On [m,n] with m ≤ n, let t = n − m. Let Z be the walk average of the product of unnormalized weights exp(βω) at the arrivals. Set W = Z exp(−tλ(β)) and X = log Z − E[log Z].

## Scope

- The intervals may overlap. C depends only on ν, β and s. No independence between the K logs is assumed. The cited paper supplies a comparison for individual logs.
- The parameter ρ in Lean is s. The family may use different intervals of a common disorder field.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.L2AndConcentration.FiniteMaximum

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.L2AndConcentration
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem integral_max_abs_centered_log_pointToPlanePartitionFunction_le : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β ρ : ℝ)
  (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hOpp : Integrable (fun r : ℝ => Real.exp ((-ρ * β) * r)) ν),
  ∃ C : ℝ, 0 < C ∧
  ∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω] (p : PMF (LatticeSite d))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  {ι : Type v} [Fintype ι] [Nonempty ι]
  (m n : ι → ℕ) (hmn : ∀ i, m i ≤ n i) (x : ι → LatticeSite d)
  (L : ℕ) (hL : ∀ i, n i - m i ≤ L),
  let F : ι → Ω → ℝ := fun i η => Real.log
    (pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η))
      (m i) (n i) (hmn i) (x i)).toReal
  let D : Ω → ℝ := fun η => Finset.univ.sup' Finset.univ_nonempty
    (fun i => |F i η - (∫ ξ, F i ξ ∂P)|)
  (∀ i, Integrable (F i) P) ∧ Integrable D P ∧
  ∀ a : ℝ, 0 < a → a ≤ ρ / 2 →
    (∫ η, D η ∂P) ≤
      Real.log (2 * (Fintype.card ι : ℝ)) / a + C * (L : ℝ) * a
)
```

## Related results

- [Theorem 4.23 · Centered log partition function under normalization](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_eq_normalized.md) · Second moments and convergence
- [Theorem 4.24 · Exponential moment bound near zero for the centered log partition function](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le.md) · Second moments and convergence
- [Theorem 4.25 · Two-sided deviations of the log partition function](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_tail_le.md) · Second moments and convergence

## Cite this result

[DP, Theorem 4.26] · `\cite[Theorem~4.26]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 4.26 in the bibliography](../bibliography.html?q=4.26)

- [Quansheng Liu, Frédérique Watbled · Theorem 6.1 and Lemma 6.4 (LW09)](../bibliography.html#LW09-r2)
- [Frédérique Watbled · Theorem 1.2, p. 132, Theorem 2.1, p. 134 and Lemma 4.1, p. 136 (Wat12)](../bibliography.html#Wat12-sa)
- [Path Overlap submission · Proof of Lemma 4.1, (4.5) and the calculation after (4.9), pp. 18–19 (MS)](../bibliography.html#ms-ref-4-26)

Liu and Watbled use conditional exponential bounds on logarithmic increments. The library allows the stated weaker opposite moment. A bound for the maximum follows by summing exponential moments and does not require independence between the variables being maximized.

Li, Sun, Wei and Zhang, submission copy, Proof of Lemma 4.1, (4.5) and the calculation after (4.9), pp. 18–19. The paper takes the maximum over a box of sites. The library allows an arbitrary finite collection of deterministic starting sites and intervals of bounded duration.

**Input to a maximum estimate** · Quansheng Liu, Frédérique Watbled · [Exponential inequalities for martingales and asymptotic properties of the free energy of directed polymers in a random environment](https://doi.org/10.1016/j.spa.2009.05.001) · [Stochastic Processes and their Applications 119(10) (2009), 3101–3132](https://doi.org/10.1016/j.spa.2009.05.001) · Published text · [arXiv 0812.1719v1](https://arxiv.org/pdf/0812.1719v1)

Published version · Theorem 6.1, (6.4)–(6.5), p. 3120, and Lemma 6.4, (6.10)–(6.12), p. 3121 · arXiv 0812.1719v1 · Theorem 6.1, (6.4)–(6.5), and Lemma 6.4, (6.9)–(6.11), pp. 16–17 · The conditional bound (6.9) in the preprint is (6.10) in print. Printed (6.9) is the martingale decomposition.

The bounds control one centered logarithm at a time. The library sums the exponential bounds over signs and intervals before estimating the expected maximum. No independence of the different intervals is needed.

**Comparison** · Frédérique Watbled · [Concentration inequalities for disordered models](https://alea.impa.br/articles/v9/09-06.pdf) · [ALEA, Latin American Journal of Probability and Mathematical Statistics 9 (2012), 129–140](https://alea.impa.br/articles/v9/09-06.pdf) · Published text

Theorem 1.2, (1.15)–(1.16), p. 132. Theorem 2.1, p. 134. Proof in §4, Lemma 4.1, p. 136

For simple symmetric walk with independent, identically distributed nonconstant disorder, take a positive inverse temperature β. Write η for the disorder at one site and assume that exp(β|η|) is integrable. Theorem 1.2 bounds exponential moments of the centered logarithm and gives two tail estimates. We compare the case of terminal weight one. Theorem 2.1 is the martingale inequality of Liu and Watbled. Lemma 4.1 uses exponential moments at both β and −β. The estimate for the maximum over a finite family uses a further bound on the exponential moment of the maximum.

**Source status** · The comparison uses the submission copy checked on 29 December 2026. Page numbers may change in the posted paper.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Q. Liu and F. Watbled**. Exponential inequalities for martingales and asymptotic properties of the free energy of directed polymers in a random environment. Stochastic Processes and their Applications 119 · Theorem 1.4, p. 3105 · Theorem 6.1, (6.4)–(6.5), p. 3120 · Lemma 6.4 and proof, pp. 3121–3122. Pilot comparison. For simple random walk, Liu and Watbled remove one time layer to bound a conditional exponential moment. In print, (6.9) is the martingale decomposition and (6.10) is the conditional estimate. The paper assumes the full two-sided moment. The library allows a smaller exponent in the opposite direction. The maximum bound follows by summing over signs and intervals.

- Quansheng Liu, Frédérique Watbled · [Exponential inequalities for martingales and asymptotic properties of the free energy of directed polymers in a random environment](https://doi.org/10.1016/j.spa.2009.05.001) · [Stochastic Processes and their Applications 119(10) (2009), 3101–3132](https://doi.org/10.1016/j.spa.2009.05.001) · [arXiv 0812.1719v1](https://arxiv.org/pdf/0812.1719v1) · [Passage](https://doi.org/10.1016/j.spa.2009.05.001)

## Proof idea

Bound the exponential of the maximum by the sum for the two signs of each log, then use Jensen’s inequality.

## Lean implementation

The concentration proofs draw on the library’s earlier free energy work adapted from Google DeepMind’s formal-papers project. The maximum estimate is a separate deduction.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/second-moments.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.integral_max_abs_centered_log_pointToPlanePartitionFunction_le.json)
