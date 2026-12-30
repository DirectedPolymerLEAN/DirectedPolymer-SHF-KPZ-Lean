# Theorem 4.23 · Centered log partition function under normalization

[Numbered index](../numbers.html#n4.23) · [DP, Theorem 4.23]

Reader’s guide · Second moments and convergence · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.L2AndConcentration
#check DirectedPolymer.log_pointToPlanePartitionFunction_centered_eq_normalized
```

[Dependency map](../maps/DirectedPolymer.log_pointToPlanePartitionFunction_centered_eq_normalized.html) · [Text](../maps/DirectedPolymer.log_pointToPlanePartitionFunction_centered_eq_normalized.md) · [Data](../maps/DirectedPolymer.log_pointToPlanePartitionFunction_centered_eq_normalized.json)

## Mathematical statement

Assume E[|βω|] < ∞ for one disorder variable. Both partition functions are positive and finite almost surely. Both logs are integrable and log Z − log W = (n − m)λ(β) almost surely. The centered logs agree almost surely.

## Comparison with the literature

**Choice of convention**

Centering the logarithm cancels the deterministic normalization. The moment estimates enter the subsequent concentration argument.

[Compare by topic](../comparisons.html#n4.23)

## Setting and notation

- The walk has independent increments with common law p on the integer lattice in dimension d ≥ 1.
- The disorder variables at distinct space-time sites are independent with common probability law ν. Expectations of functions of the field use its probability law P.
- For real β assume E[exp(βω)] is finite at a single site. Define λ(β) = log E[exp(βω)], Y = exp(βω − λ(β)) and σ(β)² = E[(Y − 1)²], allowing infinite variance.
- On [m,n] with m ≤ n, let t = n − m. Let Z be the walk average of the product of unnormalized weights exp(βω) at the arrivals. Set W = Z exp(−tλ(β)) and X = log Z − E[log Z].

## Scope

- The extra hypothesis concerns βω. In particular β = 0 does not require an integrable field.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.L2AndConcentration.CenteredLogarithms

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.L2AndConcentration
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem log_pointToPlanePartitionFunction_centered_eq_normalized : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hInt : Integrable (fun r : ℝ => β * r) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d),
  let Z : Ω → ℝ≥0∞ := fun η =>
    pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η)) m n hmn x
  let W : Ω → ℝ≥0∞ := fun η =>
    normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η) m n hmn x
  let F : Ω → ℝ := fun η => Real.log (Z η).toReal
  let H : Ω → ℝ := fun η => Real.log (W η).toReal
  (∀ᵐ η ∂P, 0 < Z η ∧ Z η < ⊤ ∧ 0 < W η ∧ W η < ⊤) ∧
  Integrable F P ∧ Integrable H P ∧
  (∀ᵐ η ∂P, F η = H η + ((n - m : ℕ) : ℝ) * cgf id ν β) ∧
  (∀ᵐ η ∂P, F η - (∫ ξ, F ξ ∂P) = H η - (∫ ξ, H ξ ∂P))
)
```

## Related results

- [Theorem 4.24 · Exponential moment bound near zero for the centered log partition function](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le.md) · Second moments and convergence
- [Theorem 4.25 · Two-sided deviations of the log partition function](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_tail_le.md) · Second moments and convergence
- [Theorem 4.26 · Expected maximum of absolute centered log partition functions](../results/DirectedPolymer.integral_max_abs_centered_log_pointToPlanePartitionFunction_le.md) · Second moments and convergence

## Cite this result

[DP, Theorem 4.23] · `\cite[Theorem~4.23]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 4.23 in the bibliography](../bibliography.html?q=4.23)

- [Quansheng Liu, Frédérique Watbled · §6, (6.1)–(6.3), pp. 3119–3120 (LW09)](../bibliography.html#LW09-sa)
- [Frédérique Watbled · Theorem 1.2, p. 132, Theorem 2.1, p. 134 and Lemma 4.1, p. 136 (Wat12)](../bibliography.html#Wat12-sa)

Liu and Watbled use conditional exponential bounds on logarithmic increments. The library allows the stated weaker opposite moment. A bound for the maximum follows by summing exponential moments and does not require independence between the variables being maximized.

**Normalization** · Quansheng Liu, Frédérique Watbled · [Exponential inequalities for martingales and asymptotic properties of the free energy of directed polymers in a random environment](https://doi.org/10.1016/j.spa.2009.05.001) · [Stochastic Processes and their Applications 119(10) (2009), 3101–3132](https://doi.org/10.1016/j.spa.2009.05.001) · Published text · [arXiv 0812.1719v1](https://arxiv.org/pdf/0812.1719v1)

Published version · §6, (6.1)–(6.3), pp. 3119–3120 · arXiv 0812.1719v1 · §6, (6.1)–(6.3), p. 15 · The normalized partition function is (6.3) in both versions.

The normalized partition function is obtained by subtracting a deterministic term in the logarithm. This term disappears on centering. The library supplies the integrability argument under its stated assumptions.

**Comparison** · Frédérique Watbled · [Concentration inequalities for disordered models](https://alea.impa.br/articles/v9/09-06.pdf) · [ALEA, Latin American Journal of Probability and Mathematical Statistics 9 (2012), 129–140](https://alea.impa.br/articles/v9/09-06.pdf) · Published text

Theorem 1.2, (1.15)–(1.16), p. 132. Theorem 2.1, p. 134. Proof in §4, Lemma 4.1, p. 136

For simple symmetric walk with independent, identically distributed nonconstant disorder, take a positive inverse temperature β. Write η for the disorder at one site and assume that exp(β|η|) is integrable. Theorem 1.2 bounds exponential moments of the centered logarithm and gives two tail estimates. We compare the case of terminal weight one. Theorem 2.1 is the martingale inequality of Liu and Watbled. Lemma 4.1 uses exponential moments at both β and −β. Dividing by the annealed partition function adds a deterministic shift to the logarithm, which disappears on centering.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Q. Liu and F. Watbled**. Exponential inequalities for martingales and asymptotic properties of the free energy of directed polymers in a random environment. Stochastic Processes and their Applications 119 · Theorem 1.4, p. 3105 · Theorem 6.1, (6.4)–(6.5), p. 3120 · Lemma 6.4 and proof, pp. 3121–3122. Pilot comparison. For simple random walk, Liu and Watbled remove one time layer to bound a conditional exponential moment. In print, (6.9) is the martingale decomposition and (6.10) is the conditional estimate. The paper assumes the full two-sided moment. The library allows a smaller exponent in the opposite direction. The maximum bound follows by summing over signs and intervals.

- Quansheng Liu, Frédérique Watbled · [Exponential inequalities for martingales and asymptotic properties of the free energy of directed polymers in a random environment](https://doi.org/10.1016/j.spa.2009.05.001) · [Stochastic Processes and their Applications 119(10) (2009), 3101–3132](https://doi.org/10.1016/j.spa.2009.05.001) · [arXiv 0812.1719v1](https://arxiv.org/pdf/0812.1719v1) · [Passage](https://doi.org/10.1016/j.spa.2009.05.001)

## Proof idea

Take the logarithm of the deterministic normalizing factor, then subtract the corresponding expectations.

## Lean implementation

The concentration proofs draw on the library’s earlier free energy work adapted from Google DeepMind’s formal-papers project. The maximum estimate is a separate deduction.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/second-moments.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.log_pointToPlanePartitionFunction_centered_eq_normalized.json)
