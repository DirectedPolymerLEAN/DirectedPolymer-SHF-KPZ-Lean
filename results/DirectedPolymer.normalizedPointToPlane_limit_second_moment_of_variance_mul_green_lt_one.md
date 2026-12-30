# Theorem 4.15 · Second moment of the limit in the L² regime

[Numbered index](../numbers.html#n4.15) · [DP, Theorem 4.15]

Reader’s guide · Second moments and convergence · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.PredictiveOverlapAndSecondMoments
#check DirectedPolymer.normalizedPointToPlane_limit_second_moment_of_variance_mul_green_lt_one
```

[Dependency map](../maps/DirectedPolymer.normalizedPointToPlane_limit_second_moment_of_variance_mul_green_lt_one.html) · [Text](../maps/DirectedPolymer.normalizedPointToPlane_limit_second_moment_of_variance_mul_green_lt_one.md) · [Data](../maps/DirectedPolymer.normalizedPointToPlane_limit_second_moment_of_variance_mul_green_lt_one.json)

## Mathematical statement

Fix m and x and suppose σ(β)² G < 1. E[W∞²] = 1/(1 − σ(β)² G).

## Comparison with the literature

**Choice of convention**

The two-walk calculation begins at the first arrival. Counting an additional initial weight, as in Comets and Liu, changes the second moment.

**Outstanding reference question**

- Check the passage in the published edition before quoting its numbering there.

[Compare by topic](../comparisons.html#n4.15)

## Setting and notation

- The walk has independent increments with common law p on the integer lattice in dimension d ≥ 1.
- The disorder variables at distinct space-time sites are independent with common probability law ν. Expectations of functions of the field use its probability law P.
- For real β assume E[exp(βω)] is finite at a single site. Define λ(β) = log E[exp(βω)], Y = exp(βω − λ(β)) and σ(β)² = E[(Y − 1)²], allowing infinite variance.
- Two independent reference walks with law p start together at the origin. Write rⱼ for the probability they meet at time j and G for the sum of rⱼ over j ≥ 1. Thus G excludes the initial meeting and may be infinite.
- Starting at time m and site x, Wₙ is the walk average of the product of normalized weights Y at the next n arrivals, with free endpoint. The initial site carries no weight. Mₙ = E[Wₙ²] averages over the field.
- W∞ denotes the almost sure limit for the same start. Lean uses the lower limit in the shifted field, and real representatives for L².

## Scope

- The same expression holds at each fixed start. The limit and the supremum of the finite-time second moments agree here by L² convergence.
- The time-one convention matters. See the Comets–Liu and Cosco–Nakajima comparisons below.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.PredictiveOverlapAndSecondMoments.B2

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.PredictiveOverlapAndSecondMoments
```

## Compute the limit second moment

Here m and x come before the proof of smallness. Keep the integral in the extended nonnegative reals.

```lean
import DirectedPolymer.PredictiveOverlapAndSecondMoments

open MeasureTheory ProbabilityTheory Filter DirectedPolymer
open scoped ENNReal Topology

variable {d : ℕ+} {Ω : Type} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)

example (m : ℕ) (x : LatticeSite d)
    (hSmall : normalizedDisorderWeightVariance ν β hExp *
      referenceWalkCollisionGreenFunction p < 1) :
    let Wlim := fun η : Ω =>
      normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
        (environmentShift m 0 (fun j => ω j η)) x
    (∫⁻ η, (Wlim η) ^ 2 ∂P) =
      (1 - normalizedDisorderWeightVariance ν β hExp *
        referenceWalkCollisionGreenFunction p)⁻¹ := by
  exact normalizedPointToPlane_limit_second_moment_of_variance_mul_green_lt_one
    p ν β hExp P ω hIndep hLaw m x hSmall
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedPointToPlane_limit_second_moment_of_variance_mul_green_lt_one : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x : LatticeSite d)
  (hSmall : normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p < 1),
  let Wlim : Ω → ℝ≥0∞ := fun η =>
    normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
      (environmentShift m 0 (fun j => ω j η)) x
  (∫⁻ η, (Wlim η) ^ 2 ∂P) = (1 - normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p)⁻¹
)
```

## Related results

- [Theorem 4.18 · Mean squared error from the second moment of the limit](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_limit_second_moment_and_mean_square_error.md) · Second moments and convergence
- [Theorem 4.14 · Collision criterion for convergence in L²](../results/DirectedPolymer.normalizedPointToPlane_tendsto_L2_iff_variance_mul_green_lt_one.md) · Second moments and convergence
- [Theorem 4.16 · Infinite second moment of the limit outside the L² regime in weak disorder](../results/DirectedPolymer.normalizedPointToPlane_limit_second_moment_eq_top_of_weakDisorder.md) · Second moments and convergence
- [Theorem 4.1 · Sharp second-moment criterion](../results/DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion.md) · Second moments and convergence

## Cite this result

[DP, Theorem 4.15] · `\cite[Theorem~4.15]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 4.15 in the bibliography](../bibliography.html?q=4.15)

- [Francis Comets, Quansheng Liu · Equations (7)–(11) and Remark 1.2 (CL17)](../bibliography.html#CL17-r1)
- [Francis Comets, Nobuo Yoshida · Theorem A and (6.3) (CY06)](../bibliography.html#r-sec)
- [Clément Cosco, Shuta Nakajima · Condition (L²) and equation (3) (CN21)](../bibliography.html#CN21-r1)

The limit in mean square identifies the second moment of the limiting variable with the limit of the finite-time second moments. A weight at the initial site would change this value.

**Comparison** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

(6.3), p. 1765

Check the simple symmetric reference law and the moment assumptions before transferring a result.

**Second moment comparison** · Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2)

Published version · §1.2, (3)–(5), (7)–(11), pp. 314–315, and Remark 1.2, p. 316 · arXiv 1605.05108v2 · pp. 2–6 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (18)–(19) · The article and the earlier copy agree on the time convention. The initial meeting is counted in both.

The paper uses simple symmetric walk in dimension at least three. For duration n in the library take duration n + 1 there and divide the second moment by 1 + σ(β)². The initial weight is independent. The display after (10) includes divergence at equality.

**Second moment with the first weight at time one** · Clément Cosco, Shuta Nakajima · [Gaussian fluctuations for the directed polymer partition function in dimension d≥3 and in the whole L2-region](https://doi.org/10.1214/20-aihp1100) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 57(2) (2021), 872–889](https://doi.org/10.1214/20-aihp1100) · [Passage checked in arXiv 1903.00997v2](https://arxiv.org/pdf/1903.00997v2)

pp. 2–3 and 17 · (2), (3), (39) and the line after (39) · Use the numbering of arXiv 1903.00997v2 only. The published passage remains to be checked.

Simple symmetric walk in dimension at least three, nonconstant disorder with all exponential moments and 0 < β < β₂. Use the value after (39). For the time-one convention of (2), the finite branch of (3) in v2 carries an extra factor 1 + σ(β)². That factor would arise from an independent weight at the initial site.

**Source status** · The preprint locations have been checked in the indicated versions. Published numbering is unconfirmed for those passages.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**F. Comets and Q. Liu**. Rate of convergence for polymers in a weak disorder. Comets and Liu, journal §§1.2–2.1, pp. 314–317 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (17)–(19). Pilot comparison. Their simple symmetric walk in d ≥ 3 collects weights at times 0 through n − 1. At length n + 1 their partition function is Wₙ here times an independent initial weight of mean one. Both the second moment and the mean squared error acquire a factor 1 + σ(β)². For their rate comparison the additional restriction λ(2β) − 2λ(β) < (2/d) log(1/π_(d)) is important. Here π_(d) is the positive return probability of the simple walk.

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

**C. Cosco and S. Nakajima**. Gaussian fluctuations for the directed polymer partition function for d ≥ 3 and in the whole L²-region. 1903.00997v2 · pp. 2–3, 9–10, 12 and 17 · (2)–(3), (22), Theorem 2.2 (25), (26)–(27), Proposition 3.1 (35) and (39). Derivation checked against arXiv v2. For simple symmetric walk in dimension d ≥ 3 and nonconstant disorder with all exponential moments, fix 0 < β < β₂. The site variance σ(β)² in this guide is κ₂(β) in (27). The authors use σ² in (39) for the fluctuation variance. The first weight in (2) is at time one. Use E[W∞²] = 1/(1 − σ(β)² G) as after (39). In v2 the finite branch of (3) has an extra factor 1 + σ(β)². Its other branch cannot describe W∞ in strong disorder. For the mean squared error Dₙ take expectations in the L¹ convergence in (25) and apply (22). Thus n^((d−2)/2) Dₙ tends to the fluctuation variance times E[W∞²]. The error decays as n^(1−d/2). In v2 the power in (26) has the opposite sign. With Rₙ the sum of meeting probabilities strictly after n, Proposition 3.1 gives a positive limit for n^((d−2)/2) Rₙ. By (39) this limit times σ(β)² E[W∞²] is the fluctuation variance. Division gives Dₙ/Rₙ → σ(β)²/(1 − σ(β)² G)². These comments refer to the preprint.

- Clément Cosco, Shuta Nakajima · [Gaussian fluctuations for the directed polymer partition function in dimension d≥3 and in the whole L2-region](https://doi.org/10.1214/20-aihp1100) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 57(2) (2021), 872–889](https://doi.org/10.1214/20-aihp1100) · [arXiv 1903.00997v2](https://arxiv.org/pdf/1903.00997v2) · [Passage](https://arxiv.org/pdf/1903.00997v2#page=10)

## Proof idea

Identify the limit second moment with the supremum and evaluate the geometric series.

## Lean implementation

The library combines earlier formalizations of martingales, sharp second moments and weak disorder.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/second-moments.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedPointToPlane_limit_second_moment_of_variance_mul_green_lt_one.json)
