# Theorem 4.14 · Collision criterion for convergence in L²

[Numbered index](../numbers.html#n4.14) · [DP, Theorem 4.14]

Reader’s guide · Second moments and convergence · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.PredictiveOverlapAndSecondMoments
#check DirectedPolymer.normalizedPointToPlane_tendsto_L2_iff_variance_mul_green_lt_one
```

[Dependency map](../maps/DirectedPolymer.normalizedPointToPlane_tendsto_L2_iff_variance_mul_green_lt_one.html) · [Text](../maps/DirectedPolymer.normalizedPointToPlane_tendsto_L2_iff_variance_mul_green_lt_one.md) · [Data](../maps/DirectedPolymer.normalizedPointToPlane_tendsto_L2_iff_variance_mul_green_lt_one.json)

## Mathematical statement

**Assumptions**

Fix the starting time m and site x.

Every Wₙ and W∞ belongs to L² and ‖Wₙ − W∞‖₂ → 0 if and only if σ(β)² G < 1.

## Comparison with the literature

**Deduction**

Uniformly bounded second moments give martingale convergence in mean square. Conversely, convergence in mean square bounds the second moments by the triangle inequality.

**Outstanding reference question**

- The criterion in terms of the return probability is explicit in Birkner. Check the remaining Cosco and Nakajima journal passage if available. No earliest-source claim is made.

[Compare by topic](../comparisons.html#n4.14)

## Setting and notation

- The walk has independent increments with common law p on the integer lattice in dimension d ≥ 1.
- The disorder variables at distinct space-time sites are independent with common probability law ν. Expectations of functions of the field use its probability law P.
- For real β assume E[exp(βω)] is finite at a single site. Define λ(β) = log E[exp(βω)], Y = exp(βω − λ(β)) and σ(β)² = E[(Y − 1)²], allowing infinite variance.
- Two independent reference walks with law p start together at the origin. Write rⱼ for the probability they meet at time j and G for the sum of rⱼ over j ≥ 1. Thus G excludes the initial meeting and may be infinite.
- Starting at time m and site x, Wₙ is the walk average of the product of normalized weights Y at the next n arrivals, with free endpoint. The initial site carries no weight. Mₙ = E[Wₙ²] averages over the field.
- W∞ denotes the almost sure limit for the same start. Lean uses the lower limit in the shifted field, and real representatives for L².

## Scope

- The equivalence is for convergence in L².
- At equality the right hand side fails. This criterion does not determine the disorder phase.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.PredictiveOverlapAndSecondMoments.B1

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.PredictiveOverlapAndSecondMoments
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedPointToPlane_tendsto_L2_iff_variance_mul_green_lt_one : (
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
  ((∀ k : ℕ, MemLp (fun η => (W k η).toReal) 2 P) ∧
    MemLp (fun η => (Wlim η).toReal) 2 P ∧
    Tendsto (fun k : ℕ => eLpNorm
      (fun η => (W k η).toReal - (Wlim η).toReal) 2 P) atTop (𝓝 0)) ↔
  normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p < 1
)
```

## Related results

- [Theorem 4.2 · Bounded second moments and convergence in L²](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_bounded_second_moments_iff_tendsto_L2.md) · Second moments and convergence
- [Theorem 4.19 · L² convergence under the second-moment condition](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_tendsto_L2_of_variance_mul_green_lt_one.md) · Second moments and convergence
- [Theorem 4.15 · Second moment of the limit in the L² regime](../results/DirectedPolymer.normalizedPointToPlane_limit_second_moment_of_variance_mul_green_lt_one.md) · Second moments and convergence
- [Theorem 4.16 · Infinite second moment of the limit outside the L² regime in weak disorder](../results/DirectedPolymer.normalizedPointToPlane_limit_second_moment_eq_top_of_weakDisorder.md) · Second moments and convergence
- [Theorem 4.1 · Sharp second-moment criterion](../results/DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion.md) · Second moments and convergence
- [Definition 4.6 · Collision Green function](../results/DirectedPolymer.referenceWalkCollisionGreenFunction.md) · Second moments and convergence
- [Definition 4.7 · Variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeightVariance.md) · Second moments and convergence

## Cite this result

[DP, Theorem 4.14] · `\cite[Theorem~4.14]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 4.14 in the bibliography](../bibliography.html?q=4.14)

- [Matthias Birkner · Discussion following Proposition 1 (Bir04)](../bibliography.html#Bir04-r1)
- [Francis Comets, Quansheng Liu · Equations (7)–(11) and Remark 1.2 (CL17)](../bibliography.html#CL17-r1)
- [Francis Comets, Tokuzo Shiga, Nobuo Yoshida · Equation (1.8) and the following discussion (CSY03)](../bibliography.html#CSY03-r1)
- [Clément Cosco, Shuta Nakajima · Condition (L²) and equation (3) (CN21)](../bibliography.html#CN21-r1)
- [Stefan Junk, Hubert Lacoin · (2)–(4) and the paragraph following (4), pp. 89–91 (JL26a)](../bibliography.html#JL26a-sd)

The simple walk criterion appears in Comets and Liu (2017) and Cosco and Nakajima (2021).

Convergence in L² forces bounded L² norms by the triangle inequality. Conversely, uniform boundedness in L² gives martingale convergence in L². This equivalence concerns a mode of convergence and does not characterize the whole weak-disorder phase.

**Second moment comparison** · Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2)

Published version · §1.2, (3)–(5), (7)–(11), pp. 314–315, and Remark 1.2, p. 316 · arXiv 1605.05108v2 · (7)–(10) and the display after (10), pp. 3–4 · The article and the earlier copy agree on the time convention. The initial meeting is counted in both.

The paper uses simple symmetric walk in dimension at least three. For duration n in the library take duration n + 1 there and divide the second moment by 1 + σ(β)². The initial weight is independent. The display after (10) includes divergence at equality.

**Simple walk criterion** · Clément Cosco, Shuta Nakajima · [Gaussian fluctuations for the directed polymer partition function in dimension d≥3 and in the whole L2-region](https://doi.org/10.1214/20-aihp1100) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 57(2) (2021), 872–889](https://doi.org/10.1214/20-aihp1100) · [Passage checked in arXiv 1903.00997v2](https://arxiv.org/pdf/1903.00997v2)

pp. 2–3 · (1)–(2) and condition (L2) · Use the numbering of arXiv 1903.00997v2 only. The published passage remains to be checked.

For simple symmetric walk in dimension at least three with all exponential moments, (L2) describes convergence in mean square. The positive-time collision sum G equals π_d/(1−π_d), where π_d is the return probability, so the strict inequalities agree. The library allows arbitrary lattice increments.

**Published threshold comparison** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf#page=4)

(2)–(4) and the paragraph following (4), pp. 89–91

Junk and Lacoin record necessity as well as sufficiency for bounded second moments under their standing hypotheses. The library considers a single admissible parameter and uses the martingale equivalence with convergence in mean square.

**Earlier criterion in terms of the return probability** · Matthias Birkner · [A Condition for Weak Disorder for Directed Polymers in Random Environment](https://doi.org/10.1214/ecp.v9-1104) · [Electronic Communications in Probability 9 (2004), 22–25](https://doi.org/10.1214/ecp.v9-1104) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/1104/1104-3654-1-PB.pdf)

Model and (1)–(2), p. 22, and the paragraph following Proposition 1, p. 23

Birkner counts meetings at positive times and gives a strict logarithmic criterion for bounded second moments. The walk is irreducible and translation invariant and the disorder has all exponential moments. The ordinary criterion after the proposition uses two independent walks. Proposition 1 itself conditions on one walk. The equivalence with convergence in mean square also uses the martingale convergence theorem.

**Strict second-moment condition for simple symmetric walk** · Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · Published text · [author manuscript dated 24 July 2002](https://www.math.nagoya-u.ac.jp/~noby/pdf/csy.pdf)

Published version · (1.7)–(1.8) and the following discussion, p. 707 · author manuscript dated 24 July 2002 · (1.7)–(1.8) and the following discussion, p. 3 · The cited discussion is on p. 707 in the journal and p. 3 in the author manuscript.

For simple symmetric walk in dimension at least three with nonconstant disorder and all exponential moments, (1.8) and the following paragraph identify the strict second-moment condition. Their q is the probability of no positive return. The return probability 1 − q equals the probability of a further meeting of two independent walks started together. Pair successive steps of the simple walk and use the fact that returns occur only at even times. The authors cite Song and Zhou for sufficiency and discuss Bolthausen and Sinai.

**Source status** · The preprint locations have been checked in the indicated versions. Published numbering is unconfirmed for those passages. No claim of priority is made for this formulation.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**F. Comets and Q. Liu**. Rate of convergence for polymers in a weak disorder. Comets and Liu, journal §§1.2–2.1, pp. 314–317 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (17)–(19). Pilot comparison. Their simple symmetric walk in d ≥ 3 collects weights at times 0 through n − 1. At length n + 1 their partition function is Wₙ here times an independent initial weight of mean one. Both the second moment and the mean squared error acquire a factor 1 + σ(β)². For their rate comparison the additional restriction λ(2β) − 2λ(β) < (2/d) log(1/π_(d)) is important. Here π_(d) is the positive return probability of the simple walk.

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

**S. Junk and H. Lacoin**. Coincidence of critical points for directed polymers for general environments and random walks. Journal, (4), p. 91, Lemma 3.3, p. 97, (25)–(26), p. 98, and §4.3, starting on p. 99. Pilot comparison. The meeting sum starts at one for a general step law. Their definition of the critical parameter takes a supremum over β ≥ 0 using a non-strict inequality. At a fixed β where the product equals one the geometric series diverges. The library considers admissible real β individually, without requiring all exponential moments.

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://doi.org/10.2140/om.2026.3.89)

## Proof idea

Apply the L² martingale equivalence to the exact supremum of the finite-time second moments.

## Lean implementation

The library combines earlier formalizations of martingales, sharp second moments and weak disorder.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/second-moments.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedPointToPlane_tendsto_L2_iff_variance_mul_green_lt_one.json)
