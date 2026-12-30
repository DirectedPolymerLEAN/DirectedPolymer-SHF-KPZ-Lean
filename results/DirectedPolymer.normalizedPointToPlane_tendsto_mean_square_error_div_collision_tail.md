# Theorem 4.21 · Asymptotic ratio of the mean squared error to the tail sum of collision probabilities

[Numbered index](../numbers.html#n4.21) · [DP, Theorem 4.21]

Reader’s guide · Second moments and convergence · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.MeanSquareConvergenceRate
#check DirectedPolymer.normalizedPointToPlane_tendsto_mean_square_error_div_collision_tail
```

[Dependency map](../maps/DirectedPolymer.normalizedPointToPlane_tendsto_mean_square_error_div_collision_tail.html) · [Text](../maps/DirectedPolymer.normalizedPointToPlane_tendsto_mean_square_error_div_collision_tail.md) · [Data](../maps/DirectedPolymer.normalizedPointToPlane_tendsto_mean_square_error_div_collision_tail.json)

## Mathematical statement

Each coordinate of a step has finite second moment. Require σ(β)² > 0 and σ(β)² G < 1. Fix m and x. Let Rₙ sum rⱼ over j > n. For every n, Rₙ is positive and finite and Dₙ is finite. As n → ∞, Dₙ/Rₙ → σ(β)²/(1 − σ(β)² G)².

## Comparison with the literature

**Different setting**

The comparison with simple symmetric walk uses the tail of the collision sum. Here the dimension governing the power bounds is the affine dimension of the step support.

**Outstanding reference question**

- Check the passage in the published edition before quoting its numbering there.

[Compare by topic](../comparisons.html#n4.21)

## Setting and notation

- The walk has independent increments with common law p on the integer lattice in dimension d ≥ 1.
- The disorder variables at distinct space-time sites are independent with common probability law ν. Expectations of functions of the field use its probability law P.
- For real β assume E[exp(βω)] is finite at a single site. Define λ(β) = log E[exp(βω)], Y = exp(βω − λ(β)) and σ(β)² = E[(Y − 1)²], allowing infinite variance.
- Two independent reference walks with law p start together at the origin. Write rⱼ for the probability they meet at time j and G for the sum of rⱼ over j ≥ 1. Thus G excludes the initial meeting and may be infinite.
- Starting at time m and site x, Wₙ is the walk average of the product of normalized weights Y at the next n arrivals, with free endpoint. The initial site carries no weight. Mₙ = E[Wₙ²] averages over the field.
- W∞ denotes the almost sure limit for the same start. Lean uses the lower limit in the shifted field, and real representatives for L².
- Dₙ = E[(W∞ − Wₙ)²] is the mean squared error.

## Scope

- This concerns the mean of the squared error. No limit law for a rescaled random variable is asserted.
- In Lean χ is σ(β)² and ρ is σ(β)² G. The first meeting probability in the tail is r at n + 1.
- In mathematical prose write σ(β)² for the variance and σ(β)² G for the product. Keep the original identifiers when quoting Lean.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.MeanSquareConvergenceRate.Ratio

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.MeanSquareConvergenceRate
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedPointToPlane_tendsto_mean_square_error_div_collision_tail : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d))
  (hL2 : ∀ b : Fin d.val, MemLp (fun z : LatticeSite d => (z b : ℝ)) 2 p.toMeasure)
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x : LatticeSite d),
  let χ := normalizedDisorderWeightVariance ν β hExp
  let ρ := χ * referenceWalkCollisionGreenFunction p
  let R : ℕ → ℝ≥0∞ := fun n =>
    ∑' k : ℕ, referenceWalkCollisionProbability p (n + k + 1)
  let W : ℕ → Ω → ℝ≥0∞ := fun n η =>
    normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m (m + n) (Nat.le_add_right m n) x
  let Wlim : Ω → ℝ≥0∞ := fun η =>
    normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
      (environmentShift m 0 (fun j => ω j η)) x
  let D : ℕ → ℝ≥0∞ := fun n =>
    ∫⁻ η, ENNReal.ofReal (((Wlim η).toReal - (W n η).toReal) ^ 2) ∂P
  0 < χ → ρ < 1 →
    (∀ n : ℕ, 0 < R n ∧ R n < ⊤ ∧ D n < ⊤) ∧
    Tendsto (fun n : ℕ => D n / R n) atTop (𝓝 (χ / (1 - ρ) ^ 2))
)
```

## Related results

- [Theorem 2.3 · Summability of weighted collision probabilities](../results/DirectedPolymer.referenceWalkCollisionProbability_rpow_summable_iff_of_memLp.md) · Random walks and collisions
- [Theorem 2.18 · Two-sided bounds on the probability of meeting at a fixed time](../results/DirectedPolymer.referenceWalkCollisionProbability_two_sided_of_memLp.md) · Random walks and collisions
- [Theorem 4.18 · Mean squared error from the second moment of the limit](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_limit_second_moment_and_mean_square_error.md) · Second moments and convergence
- [Theorem 4.20 · Tail of a defective renewal measure](../results/DirectedPolymer.tendsto_renewalMassFunction_tail_div_gap_tail.md) · Second moments and convergence
- [Theorem 4.22 · Two-sided power bounds for the mean squared error](../results/DirectedPolymer.normalizedPointToPlane_mean_square_error_two_sided_of_memLp.md) · Second moments and convergence
- [Theorem 4.15 · Second moment of the limit in the L² regime](../results/DirectedPolymer.normalizedPointToPlane_limit_second_moment_of_variance_mul_green_lt_one.md) · Second moments and convergence

## Cite this result

[DP, Theorem 4.21] · `\cite[Theorem~4.21]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 4.21 in the bibliography](../bibliography.html?q=4.21)

- [Francis Comets, Quansheng Liu · Proposition 2.1, equations (17)–(19) (CL17)](../bibliography.html#CL17-r2)
- [Clément Cosco, Shuta Nakajima · Theorem 2.2, equations (25)–(26), and Proposition 3.1, equation (35) (CN21)](../bibliography.html#CN21-r2)
- [Sergey Foss, Dmitry Korshunov, Stan Zachary · Theorems 3.29(i) and 3.37 (FKZ13)](../bibliography.html#FKZ13-r1)

For simple symmetric walk the ratio follows from the conditional variance limit of Cosco and Nakajima. The library proves it for more general walks by estimating the tail of a renewal sum.

**Rate comparison** · Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2)

Published version · Remark 1.2, p. 316, and §2.1, Proposition 2.1, (17)–(19), p. 317 · arXiv 1605.05108v2 · pp. 2–6 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (18)–(19) · The stronger hypothesis of Proposition 2.1 appears in both editions.

Their mean square asymptotic is for simple symmetric walk under a stricter assumption than bounded second moments. Removing the initial independent weight divides the squared error in mean by 1 + σ(β)² and shifts the duration by one. The library uses the collision tail for the given step law.

**Rate for simple symmetric walk** · Clément Cosco, Shuta Nakajima · [Gaussian fluctuations for the directed polymer partition function in dimension d≥3 and in the whole L2-region](https://doi.org/10.1214/20-aihp1100) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 57(2) (2021), 872–889](https://doi.org/10.1214/20-aihp1100) · [Passage checked in arXiv 1903.00997v2](https://arxiv.org/pdf/1903.00997v2)

pp. 2–3, 9–10, 12 and 17 · (2), (22), Theorem 2.2 and (25)–(27) on p. 10, Proposition 3.1 (35) and (39) · Use the numbering of arXiv 1903.00997v2 only. The published passage remains to be checked.

Simple symmetric walk in dimension at least three, nonconstant disorder with all exponential moments and 0 < β < β₂. Take expectations in (25) and use (22). The exponent printed in (26) of arXiv 1903.00997v2 has the opposite sign. Divide by the scaled tail in (35), starting strictly after n. With (39) this gives the ratio for this walk. The site variance σ(β)² here is their κ₂(β). Their σ² in (39) is the fluctuation variance. The library uses a renewal argument for more general walks.

**Random sum comparison** · Sergey Foss, Dmitry Korshunov, Stan Zachary · [An Introduction to Heavy-Tailed and Subexponential Distributions](https://doi.org/10.1007/978-1-4614-7101-1) · [Springer, 2nd edition (2013)](https://doi.org/10.1007/978-1-4614-7101-1) · Book

Second edition, Theorem 3.29(i), p. 57, (3.42) and Theorem 3.37, (3.43), pp. 69–70 (PDF pp. 69, 81–82)

Normalize the positive gap weights by their total mass. The unit-shift and half-argument tail bounds give a long tail and dominated variation. The resulting gap law is subexponential. An independent geometric number of gaps, starting at one, has a finite exponential moment. The polymer application additionally uses the collision tail and the martingale error identity.

**Source status** · The preprint locations have been checked in the indicated versions. Published numbering is unconfirmed for those passages.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**F. Comets and Q. Liu**. Rate of convergence for polymers in a weak disorder. Comets and Liu, journal §§1.2–2.1, pp. 314–317 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (17)–(19). Pilot comparison. Their simple symmetric walk in d ≥ 3 collects weights at times 0 through n − 1. At length n + 1 their partition function is Wₙ here times an independent initial weight of mean one. Both the second moment and the mean squared error acquire a factor 1 + σ(β)². For their rate comparison the additional restriction λ(2β) − 2λ(β) < (2/d) log(1/π_(d)) is important. Here π_(d) is the positive return probability of the simple walk.

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

**C. Cosco and S. Nakajima**. Gaussian fluctuations for the directed polymer partition function for d ≥ 3 and in the whole L²-region. 1903.00997v2 · pp. 2–3, 9–10, 12 and 17 · (2)–(3), (22), Theorem 2.2 (25), (26)–(27), Proposition 3.1 (35) and (39). Derivation checked against arXiv v2. For simple symmetric walk in dimension d ≥ 3 and nonconstant disorder with all exponential moments, fix 0 < β < β₂. The site variance σ(β)² in this guide is κ₂(β) in (27). The authors use σ² in (39) for the fluctuation variance. The first weight in (2) is at time one. Use E[W∞²] = 1/(1 − σ(β)² G) as after (39). In v2 the finite branch of (3) has an extra factor 1 + σ(β)². Its other branch cannot describe W∞ in strong disorder. For the mean squared error Dₙ take expectations in the L¹ convergence in (25) and apply (22). Thus n^((d−2)/2) Dₙ tends to the fluctuation variance times E[W∞²]. The error decays as n^(1−d/2). In v2 the power in (26) has the opposite sign. With Rₙ the sum of meeting probabilities strictly after n, Proposition 3.1 gives a positive limit for n^((d−2)/2) Rₙ. By (39) this limit times σ(β)² E[W∞²] is the fluctuation variance. Division gives Dₙ/Rₙ → σ(β)²/(1 − σ(β)² G)². These comments refer to the preprint.

- Clément Cosco, Shuta Nakajima · [Gaussian fluctuations for the directed polymer partition function in dimension d≥3 and in the whole L2-region](https://doi.org/10.1214/20-aihp1100) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 57(2) (2021), 872–889](https://doi.org/10.1214/20-aihp1100) · [arXiv 1903.00997v2](https://arxiv.org/pdf/1903.00997v2) · [Passage](https://arxiv.org/pdf/1903.00997v2#page=10)

**S. Foss, D. Korshunov and S. Zachary**. An Introduction to Heavy-Tailed and Subexponential Distributions. Second edition, Theorem 3.29(i), p. 57, and (3.42)–(3.43) with Theorem 3.37, pp. 69–70 (PDF pp. 69, 81–82). Pilot comparison. A derivation from the two theorems is needed. Normalize the gaps to probabilities qⱼ/b. The tail assumptions give long-tailedness and dominated variation, hence subexponentiality by Theorem 3.29(i). For independent gaps with that law take an independent K with P(K=k) = (1−b)b^(k−1) for k ≥ 1. It has an exponential moment. By Theorem 3.37 the probability that their sum through K exceeds n is asymptotic to Qₙ/[b(1−b)]. The strict renewal tail is b/(1−b) times this probability. The library proves the result by a recurrence.

- Sergey Foss, Dmitry Korshunov, Stan Zachary · [An Introduction to Heavy-Tailed and Subexponential Distributions](https://doi.org/10.1007/978-1-4614-7101-1) · [Springer, 2nd edition (2013)](https://doi.org/10.1007/978-1-4614-7101-1) · [Passage](https://doi.org/10.1007/978-1-4614-7101-1)

## Proof idea

Use the martingale error identity and apply the strict renewal tail result to qⱼ = σ(β)² rⱼ.

## Lean implementation

The rate proof combines local results on renewal, the walk and the martingale. The earlier renewal code includes adaptations of convolution arguments from Google DeepMind’s formal-papers project.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/second-moments.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedPointToPlane_tendsto_mean_square_error_div_collision_tail.json)
