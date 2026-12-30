# Theorem 4.18 · Mean squared error from the second moment of the limit

[Numbered index](../numbers.html#n4.18) · [DP, Theorem 4.18]

Reader’s guide · Second moments and convergence · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.L2AndConcentration
#check DirectedPolymer.normalizedPointToPlanePartitionFunction_limit_second_moment_and_mean_square_error
```

[Dependency map](../maps/DirectedPolymer.normalizedPointToPlanePartitionFunction_limit_second_moment_and_mean_square_error.html) · [Text](../maps/DirectedPolymer.normalizedPointToPlanePartitionFunction_limit_second_moment_and_mean_square_error.md) · [Data](../maps/DirectedPolymer.normalizedPointToPlanePartitionFunction_limit_second_moment_and_mean_square_error.json)

## Mathematical statement

Fix m, x and suppose supₙ Mₙ is finite. E[W∞²] = supₙ Mₙ and Dₖ + Mₖ = supₙ Mₙ for every k ≥ 0.

## Comparison with the literature

**Deduction**

The uniform second-moment bound gives convergence in mean square. The resulting error formula uses the martingale property.

[Compare by topic](../comparisons.html#n4.18)

## Setting and notation

- The walk has independent increments with common law p on the integer lattice in dimension d ≥ 1.
- The disorder variables at distinct space-time sites are independent with common probability law ν. Expectations of functions of the field use its probability law P.
- For real β assume E[exp(βω)] is finite at a single site. Define λ(β) = log E[exp(βω)], Y = exp(βω − λ(β)) and σ(β)² = E[(Y − 1)²], allowing infinite variance.
- Starting at time m and site x, Wₙ is the walk average of the product of normalized weights Y at the next n arrivals, with free endpoint. The initial site carries no weight. Mₙ = E[Wₙ²] averages over the field.
- W∞ denotes the almost sure limit for the same start. Lean uses the lower limit in the shifted field, and real representatives for L².
- Dₙ = E[(W∞ − Wₙ)²] is the mean squared error.

## Scope

- All durations use the same fixed starting time and site.
- For each fixed k the decomposition is additive in squared L² norms.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.L2AndConcentration.LimitError

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.L2AndConcentration
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedPointToPlanePartitionFunction_limit_second_moment_and_mean_square_error : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x : LatticeSite d),
  let W : ℕ → Ω → ℝ≥0∞ := fun k η =>
    normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m (m + k) (Nat.le_add_right m k) x
  let Wlim : Ω → ℝ≥0∞ := fun η =>
    normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
      (environmentShift m 0 (fun j => ω j η)) x
  let M : ℕ → ℝ≥0∞ := fun k => ∫⁻ η, (W k η) ^ 2 ∂P
  (⨆ k : ℕ, M k) < ⊤ →
    (∫⁻ η, (Wlim η) ^ 2 ∂P) = (⨆ k : ℕ, M k) ∧
    ∀ k : ℕ, (∫⁻ η, ENNReal.ofReal
      (((Wlim η).toReal - (W k η).toReal) ^ 2) ∂P) + M k = (⨆ j : ℕ, M j)
)
```

## Related results

- [Theorem 4.2 · Bounded second moments and convergence in L²](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_bounded_second_moments_iff_tendsto_L2.md) · Second moments and convergence
- [Theorem 4.21 · Asymptotic ratio of the mean squared error to the tail sum of collision probabilities](../results/DirectedPolymer.normalizedPointToPlane_tendsto_mean_square_error_div_collision_tail.md) · Second moments and convergence
- [Theorem 4.15 · Second moment of the limit in the L² regime](../results/DirectedPolymer.normalizedPointToPlane_limit_second_moment_of_variance_mul_green_lt_one.md) · Second moments and convergence

## Cite this result

[DP, Theorem 4.18] · `\cite[Theorem~4.18]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 4.18 in the bibliography](../bibliography.html?q=4.18)

- [Francis Comets, Quansheng Liu · §1.2, (3)–(5), (7)–(11), pp. 314–315, and Remark 1.2, p. 316 (CL17)](../bibliography.html#CL17-sc)
- [Yakov G. Sinai · Assumption (1), Theorems 1 and 3, pp. 175–176 (Sin95)](../bibliography.html#Sin95-sc)
- [Renming Song, Xian Yin Zhou · Return-probability identity (2), p. 281. For the sufficient condition and second-moment estimate see Lemma 1 and its proof, pp. 282–283. (SZ96)](../bibliography.html#SZ96-sa)

Apply the martingale convergence criterion to a uniform second-moment bound. In comparing with Comets and Liu account for the independent initial weight in their convention.

**Martingale comparison** · Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2)

Published version · §1.2, (3)–(5), (7)–(11), pp. 314–315, and Remark 1.2, p. 316 · arXiv 1605.05108v2 · pp. 2–6 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (18)–(19) · The article and the earlier copy agree on the time convention. The initial meeting is counted in both.

The paper uses the strict second-moment condition for simple symmetric walk. Bounded second moments imply convergence in mean square. Statements about the limit outside that range require a separate argument.

**Background on the sufficient condition** · Renming Song, Xian Yin Zhou · [A remark on diffusion of directed polymers in random environments](https://doi.org/10.1007/bf02175566) · [Journal of Statistical Physics 85(1-2) (1996), 277–289](https://doi.org/10.1007/bf02175566) · Published text

Return-probability identity (2), p. 281. For the sufficient condition and second-moment estimate see Lemma 1 and its proof, pp. 282–283.

The argument gives a sufficient bound for simple symmetric walk in dimension greater than two. The error formula here uses the martingale property and convergence in mean square.

**Earlier argument** · Yakov G. Sinai · [A remark concerning random walks with random potentials](https://doi.org/10.4064/fm-147-2-173-180) · [Fundamenta Mathematicae 147(2) (1995), 173–180](https://doi.org/10.4064/fm-147-2-173-180) · [Article text](https://matwbn.icm.edu.pl/ksiazki/fm/fm147/fm14725.pdf)

Assumption (1), Theorems 1 and 3, pp. 175–176

The proof sums squared norms over selected meeting times for simple walk.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**F. Comets and Q. Liu**. Rate of convergence for polymers in a weak disorder. Comets and Liu, journal §§1.2–2.1, pp. 314–317 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (17)–(19). Pilot comparison. Their simple symmetric walk in d ≥ 3 collects weights at times 0 through n − 1. At length n + 1 their partition function is Wₙ here times an independent initial weight of mean one. Both the second moment and the mean squared error acquire a factor 1 + σ(β)². For their rate comparison the additional restriction λ(2β) − 2λ(β) < (2/d) log(1/π_(d)) is important. Here π_(d) is the positive return probability of the simple walk.

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

**C. Cosco and S. Nakajima**. Gaussian fluctuations for the directed polymer partition function for d ≥ 3 and in the whole L²-region. 1903.00997v2 · pp. 2–3, 9–10, 12 and 17 · (2)–(3), (22), Theorem 2.2 (25), (26)–(27), Proposition 3.1 (35) and (39). Derivation checked against arXiv v2. For simple symmetric walk in dimension d ≥ 3 and nonconstant disorder with all exponential moments, fix 0 < β < β₂. The site variance σ(β)² in this guide is κ₂(β) in (27). The authors use σ² in (39) for the fluctuation variance. The first weight in (2) is at time one. Use E[W∞²] = 1/(1 − σ(β)² G) as after (39). In v2 the finite branch of (3) has an extra factor 1 + σ(β)². Its other branch cannot describe W∞ in strong disorder. For the mean squared error Dₙ take expectations in the L¹ convergence in (25) and apply (22). Thus n^((d−2)/2) Dₙ tends to the fluctuation variance times E[W∞²]. The error decays as n^(1−d/2). In v2 the power in (26) has the opposite sign. With Rₙ the sum of meeting probabilities strictly after n, Proposition 3.1 gives a positive limit for n^((d−2)/2) Rₙ. By (39) this limit times σ(β)² E[W∞²] is the fluctuation variance. Division gives Dₙ/Rₙ → σ(β)²/(1 − σ(β)² G)². These comments refer to the preprint.

- Clément Cosco, Shuta Nakajima · [Gaussian fluctuations for the directed polymer partition function in dimension d≥3 and in the whole L2-region](https://doi.org/10.1214/20-aihp1100) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 57(2) (2021), 872–889](https://doi.org/10.1214/20-aihp1100) · [arXiv 1903.00997v2](https://arxiv.org/pdf/1903.00997v2) · [Passage](https://arxiv.org/pdf/1903.00997v2#page=10)

## Proof idea

Use conditional expectation of the limit and orthogonality of the remaining martingale increments.

## Lean implementation

The library uses Mathlib conditional expectation and its own martingale results.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/second-moments.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedPointToPlanePartitionFunction_limit_second_moment_and_mean_square_error.json)
