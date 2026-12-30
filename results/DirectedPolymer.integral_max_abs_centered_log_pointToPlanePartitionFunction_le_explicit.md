# Theorem 15.20 · Explicit bound on the expected maximum of absolute centered log partition functions

[Numbered index](../numbers.html#n15.20) · [DP, Theorem 15.20]

Reader’s guide · Site weights, Gaussian disorder and concentration · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.LogPartitionFunctionConcentration.C3
#check DirectedPolymer.integral_max_abs_centered_log_pointToPlanePartitionFunction_le_explicit
```

[Dependency map](../maps/DirectedPolymer.integral_max_abs_centered_log_pointToPlanePartitionFunction_le_explicit.html) · [Text](../maps/DirectedPolymer.integral_max_abs_centered_log_pointToPlanePartitionFunction_le_explicit.md) · [Data](../maps/DirectedPolymer.integral_max_abs_centered_log_pointToPlanePartitionFunction_le_explicit.json)

## Mathematical statement

**Assumptions**

Assume 0 < ρ ≤ 1 and finite exponential moments at β and −ρβ.

For M ≥ 1 deterministic choices of starting site and interval for the same walk and field, with durations at most L, the expected maximum of the absolute centered logarithms is at most log(2M)/u + L(A − 1)u/ρ² for every 0 < u ≤ ρ.

## Comparison with the literature

**Different hypotheses or conclusions · Manuscript comparison**

The coefficient retains the excess of the negative moment above one. The bound on the finite maximum uses no independence among the logarithms.

**Outstanding reference question**

- Check the numbering and pages against the posted arXiv version when it appears.

[Compare by topic](../comparisons.html#n15.20)

## Setting and notation

- X is the logarithm of the partition function minus its expectation over the disorder. A is the negative moment of order −ρ of a normalized weight.
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- The constant uses A − 1. The different intervals and starting sites in a maximum can use the same disorder field.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.LogPartitionFunctionConcentration.C3

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.LogPartitionFunctionConcentration.C3
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem integral_max_abs_centered_log_pointToPlanePartitionFunction_le_explicit : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (β ρ : ℝ)
  (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hOpp : Integrable (fun r : ℝ => Real.exp ((-ρ * β) * r)) ν),
  let Y : ℝ → ℝ := fun r => (normalizedDisorderWeight ν β hExp r).val
  let A : ℝ := ∫ r, (Y r) ^ (-ρ) ∂ν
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
  ∀ u : ℝ, 0 < u → u ≤ ρ →
    (∫ η, D η ∂P) ≤
      Real.log (2 * (Fintype.card ι : ℝ)) / u + (L : ℝ) * (A - 1) * u / ρ ^ 2
)
```

## Related results

- [Theorem 15.19 · Explicit tail estimates for the centered log partition function](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_tail_le_explicit.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.1 · Real moments of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_real_moment.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.2 · Derivative of normalized finite-volume free energy in Gaussian disorder](../results/DirectedPolymer.hasDerivAt_normalizedFiniteFreeEnergy_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.3 · Explicit exponential moment bound for the centered log partition function](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le_explicit.md) · Site weights, Gaussian disorder and concentration

## Cite this result

[DP, Theorem 15.20] · `\cite[Theorem~15.20]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 15.20 in the bibliography](../bibliography.html?q=15.20)

- [Quansheng Liu, Frédérique Watbled · Theorem 6.1 and Lemma 6.4 (LW09)](../bibliography.html#LW09-r2)
- [Frédérique Watbled · Theorem 1.2, p. 132, Theorem 2.1, p. 134 and Lemma 4.1, p. 136 (Wat12)](../bibliography.html#Wat12-sa)
- [Path Overlap submission · Proof of Lemma 4.1, (4.5) and the calculation after (4.9), pp. 18–19 (MS)](../bibliography.html#ms-ref-4-26)

Compare the martingale argument of Liu and Watbled and the later concentration result of Watbled. The coefficient here retains the excess of the negative moment above one. The maximum bound uses a finite collection without an independence requirement between its members.

Li, Sun, Wei and Zhang, submission copy, Proof of Lemma 4.1, (4.5) and the calculation after (4.9), pp. 18–19. Both arguments sum the two exponential bounds and apply Jensen’s inequality. The library uses the improved coefficient of Theorem 15.3 and allows any finite family of deterministic starts and time intervals.

**Concentration comparison** · Quansheng Liu, Frédérique Watbled · [Exponential inequalities for martingales and asymptotic properties of the free energy of directed polymers in a random environment](https://doi.org/10.1016/j.spa.2009.05.001) · [Stochastic Processes and their Applications 119(10) (2009), 3101–3132](https://doi.org/10.1016/j.spa.2009.05.001) · Published text · [arXiv 0812.1719v1](https://arxiv.org/pdf/0812.1719v1)

Published version · Theorem 6.1, (6.4)–(6.5), p. 3120, and Lemma 6.4 with (6.10)–(6.23), pp. 3121–3122 · arXiv 0812.1719v1 · Theorem 6.1, (6.4)–(6.5), and Lemma 6.4, (6.9)–(6.11), pp. 16–17 · The conditional bound (6.9) in the preprint is (6.10) in print. Printed (6.9) is the martingale decomposition.

Liu and Watbled estimate the conditional exponential moment by removing one layer. Their bound for one centered logarithm uses the full two-sided moment. The library’s coefficient involving the negative moment minus one, the closed parameter interval and the finite maximum require further estimates.

**Comparison** · Frédérique Watbled · [Concentration inequalities for disordered models](https://alea.impa.br/articles/v9/09-06.pdf) · [ALEA, Latin American Journal of Probability and Mathematical Statistics 9 (2012), 129–140](https://alea.impa.br/articles/v9/09-06.pdf) · Published text

Theorem 1.2, (1.15)–(1.16), p. 132. Theorem 2.1, p. 134. Proof in §4, Lemma 4.1, p. 136

For simple symmetric walk with independent, identically distributed nonconstant disorder, take a positive inverse temperature β. Write η for the disorder at one site and assume that exp(β|η|) is integrable. Theorem 1.2 bounds exponential moments of the centered logarithm and gives two tail estimates. We compare the case of terminal weight one. Theorem 2.1 is the martingale inequality of Liu and Watbled. Lemma 4.1 uses exponential moments at both β and −β. The estimate for a finite maximum uses Theorem 15.3 and a sum of exponential moment bounds. The random variables may be dependent.

**Source status** · The comparison uses the submission copy checked on 29 December 2026. Page numbers may change in the posted paper.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Liu and Watbled · Watbled**. Concentration of the log partition function. Liu and Watbled, Theorem 6.1 and Lemma 6.4, pp. 3120–3122 · Watbled, Theorem 1.2, (1.15)–(1.16), p. 132. Theorem 2.1, p. 134. Proof in §4, Lemma 4.1, p. 136. Comparison from the recorded source review. The explicit coefficient involving the negative moment minus one is an additional estimate.

- Quansheng Liu, Frédérique Watbled · [Exponential inequalities for martingales and asymptotic properties of the free energy of directed polymers in a random environment](https://doi.org/10.1016/j.spa.2009.05.001) · [Stochastic Processes and their Applications 119(10) (2009), 3101–3132](https://doi.org/10.1016/j.spa.2009.05.001) · [arXiv 0812.1719v1](https://arxiv.org/pdf/0812.1719v1) · [Passage](https://doi.org/10.1016/j.spa.2009.05.001)

- Frédérique Watbled · [Concentration inequalities for disordered models](https://alea.impa.br/articles/v9/09-06.pdf) · [ALEA, Latin American Journal of Probability and Mathematical Statistics 9 (2012), 129–140](https://alea.impa.br/articles/v9/09-06.pdf) · [arXiv 1010.4914v3](https://arxiv.org/pdf/1010.4914v3) · [Passage](https://alea.impa.br/articles/v9/09-06.pdf)

## Proof idea

Apply Jensen’s inequality to the exponential of the maximum absolute centered logarithm multiplied by the positive parameter. Bound the exponential of the maximum by the sum of the exponentials for both signs and all choices of interval and site. Use the common duration bound in each term, take logarithms and divide by the parameter. The argument allows dependence between the choices.

## Lean implementation

The layer and product arguments adapt the earlier port of the concentration proof from Google DeepMind’s formal-papers project. The explicit constants are local.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/weights.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.integral_max_abs_centered_log_pointToPlanePartitionFunction_le_explicit.json)
