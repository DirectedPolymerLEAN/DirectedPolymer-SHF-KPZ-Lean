# Theorem 4.19 · L² convergence under the second-moment condition

[Numbered index](../numbers.html#n4.19) · [DP, Theorem 4.19]

Reader’s guide · Second moments and convergence · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.L2AndConcentration
#check DirectedPolymer.normalizedPointToPlanePartitionFunction_tendsto_L2_of_variance_mul_green_lt_one
```

[Dependency map](../maps/DirectedPolymer.normalizedPointToPlanePartitionFunction_tendsto_L2_of_variance_mul_green_lt_one.html) · [Text](../maps/DirectedPolymer.normalizedPointToPlanePartitionFunction_tendsto_L2_of_variance_mul_green_lt_one.md) · [Data](../maps/DirectedPolymer.normalizedPointToPlanePartitionFunction_tendsto_L2_of_variance_mul_green_lt_one.json)

## Mathematical statement

Assume σ(β)² G < 1. Fix the starting time m and site x. The supremum of Mₙ is at most 1/(1 − σ(β)² G). Each Wₙ and W∞ is in L² and Wₙ converges to W∞ in L².

## Comparison with the literature

**Deduction**

Uniformly bounded second moments give martingale convergence in mean square. Conversely, convergence in mean square bounds the second moments by the triangle inequality.

**Outstanding reference question**

- The journal convention is verified. Check Bolthausen’s original statement and hypotheses.

[Compare by topic](../comparisons.html#n4.19)

## Setting and notation

- The walk has independent increments with common law p on the integer lattice in dimension d ≥ 1.
- The disorder variables at distinct space-time sites are independent with common probability law ν. Expectations of functions of the field use its probability law P.
- For real β assume E[exp(βω)] is finite at a single site. Define λ(β) = log E[exp(βω)], Y = exp(βω − λ(β)) and σ(β)² = E[(Y − 1)²], allowing infinite variance.
- Two independent reference walks with law p start together at the origin. Write rⱼ for the probability they meet at time j and G for the sum of rⱼ over j ≥ 1. Thus G excludes the initial meeting and may be infinite.
- Starting at time m and site x, Wₙ is the walk average of the product of normalized weights Y at the next n arrivals, with free endpoint. The initial site carries no weight. Mₙ = E[Wₙ²] averages over the field.
- W∞ denotes the almost sure limit for the same start. Lean uses the lower limit in the shifted field, and real representatives for L².

## Scope

- Use this version to obtain a bound and convergence together. The smallness proof precedes the start time and site in the Lean arguments.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.L2AndConcentration.CollisionCriterion

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.L2AndConcentration
```

## Obtain convergence of the L² norm of the difference

The proof of smallness comes before m and x. The result uses real representatives of the extended partition functions.

```lean
import DirectedPolymer.L2AndConcentration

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
    let W := fun (k : ℕ) (η : Ω) =>
      normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) m (m + k) (Nat.le_add_right m k) x
    let Wlim := fun η : Ω =>
      normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
        (environmentShift m 0 (fun j => ω j η)) x
    Tendsto (fun k : ℕ => eLpNorm
      (fun η => (W k η).toReal - (Wlim η).toReal) 2 P) atTop (𝓝 0) := by
  obtain ⟨_, _, _, hconv⟩ :=
    normalizedPointToPlanePartitionFunction_tendsto_L2_of_variance_mul_green_lt_one
      p ν β hExp P ω hIndep hLaw hSmall m x
  exact hconv
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedPointToPlanePartitionFunction_tendsto_L2_of_variance_mul_green_lt_one : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hSmall : normalizedDisorderWeightVariance ν β hExp *
    referenceWalkCollisionGreenFunction p < 1)
  (m : ℕ) (x : LatticeSite d),
  let W : ℕ → Ω → ℝ≥0∞ := fun k η =>
    normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m (m + k) (Nat.le_add_right m k) x
  let Wlim : Ω → ℝ≥0∞ := fun η =>
    normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
      (environmentShift m 0 (fun j => ω j η)) x
  let M : ℕ → ℝ≥0∞ := fun k => ∫⁻ η, (W k η) ^ 2 ∂P
  (⨆ k : ℕ, M k) ≤ (1 - normalizedDisorderWeightVariance ν β hExp *
    referenceWalkCollisionGreenFunction p)⁻¹ ∧
  (∀ k : ℕ, MemLp (fun η => (W k η).toReal) 2 P) ∧
  MemLp (fun η => (Wlim η).toReal) 2 P ∧
  Tendsto (fun k : ℕ => eLpNorm
    (fun η => (W k η).toReal - (Wlim η).toReal) 2 P) atTop (𝓝 0)
)
```

## Related results

- [Theorem 4.2 · Bounded second moments and convergence in L²](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_bounded_second_moments_iff_tendsto_L2.md) · Second moments and convergence
- [Theorem 4.14 · Collision criterion for convergence in L²](../results/DirectedPolymer.normalizedPointToPlane_tendsto_L2_iff_variance_mul_green_lt_one.md) · Second moments and convergence
- [Theorem 4.1 · Sharp second-moment criterion](../results/DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion.md) · Second moments and convergence

## Cite this result

[DP, Theorem 4.19] · `\cite[Theorem~4.19]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 4.19 in the bibliography](../bibliography.html?q=4.19)

- [Matthias Birkner · p. 23, paragraph following Proposition 1 (Bir04)](../bibliography.html#Bir04-sc)
- [Erwin Bolthausen · [CL17] · §1.2, (3)–(4) and the credit immediately before (9), p. 314, and [5], p. 335 (Bol89)](../bibliography.html#Bol89-sb)
- [Francis Comets, Quansheng Liu · §1.2, (3)–(5), (7)–(11), pp. 314–315, and Remark 1.2, p. 316 (CL17)](../bibliography.html#CL17-sc)
- [Yakov G. Sinai · Theorems 1 and 3 (Sin95)](../bibliography.html#Sin95-r1)
- [Renming Song, Xian Yin Zhou · Lemma 1 (SZ96)](../bibliography.html#SZ96-r1)

Sinai gives an orthogonal series argument. Song and Zhou give an early sufficient condition for L² convergence.

The same constant applies at any fixed starting time and site. The proof needs a bound for all durations. Controlling only the limit would leave a gap.

**Earlier primary argument** · Yakov G. Sinai · [A remark concerning random walks with random potentials](https://doi.org/10.4064/fm-147-2-173-180) · [Fundamenta Mathematicae 147(2) (1995), 173–180](https://doi.org/10.4064/fm-147-2-173-180) · [Article text](https://matwbn.icm.edu.pl/ksiazki/fm/fm147/fm14725.pdf#page=3)

Definitions on pp. 173–175, assumption (1), Theorem 1 with proof and Theorem 3, pp. 175–176

For simple symmetric walk, Sinai’s α is the sum of the positive-time meeting probabilities and his λ is the relative variance of the exponential weight. The strict condition is the same. The proof sums the squared norms of orthogonal terms in the future expansion as a geometric series. Theorem 3 gives positivity. The initial site is included in his path weight. The forward series here uses strictly later times.

**Earlier proof** · Renming Song, Xian Yin Zhou · [A remark on diffusion of directed polymers in random environments](https://doi.org/10.1007/bf02175566) · [Journal of Statistical Physics 85(1-2) (1996), 277–289](https://doi.org/10.1007/bf02175566) · Published text

Return-probability identity (2), p. 281. For the sufficient condition and second-moment estimate see Lemma 1 and its proof, pp. 282–283.

For simple symmetric walk in dimension greater than two, sum the contributions of selected meetings. If p is the probability of a positive return, then G = p/(1 − p). Their sufficient condition becomes σ(β)² G < 1. This proves sufficiency in their model. The passage to convergence in mean square uses the martingale convergence theorem.

**Classical comparison** · Matthias Birkner · [A Condition for Weak Disorder for Directed Polymers in Random Environment](https://doi.org/10.1214/ecp.v9-1104) · [Electronic Communications in Probability 9 (2004), 22–25](https://doi.org/10.1214/ecp.v9-1104) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/1104/1104-3654-1-PB.pdf#page=2)

p. 23, paragraph following Proposition 1

The ordinary two-walk condition is discussed here for a transient walk. Proposition 1 itself conditions on one path and gives a different sufficient condition.

**Second moment comparison** · Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2)

Published version · §1.2, (3)–(5), (7)–(11), pp. 314–315, and Remark 1.2, p. 316 · arXiv 1605.05108v2 · (7)–(10) and the display after (10), pp. 3–4 · The article and the earlier copy agree on the time convention. The initial meeting is counted in both.

The paper uses simple symmetric walk in dimension at least three. For duration n in the library take duration n + 1 there and divide the second moment by 1 + σ(β)². The initial weight is independent. The display after (10) includes divergence at equality.

**Historical lead** · Erwin Bolthausen · [A note on the diffusion of directed polymers in a random environment](https://doi.org/10.1007/bf01218584) · [Communications in Mathematical Physics 123(4) (1989), 529–534](https://doi.org/10.1007/bf01218584) · Indirect reference · original passage unverified

Through Francis Comets, Quansheng Liu · §1.2, (3)–(4) and the credit immediately before (9), p. 314, and [5], p. 335

Comets and Liu trace the second-moment calculation to Bolthausen. The library passes from the uniform second-moment bound to convergence in L² for each fixed starting time and site.

**Source status** · The earlier results marked indirect are described through the cited accounts.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**M. Birkner**. A condition for weak disorder for directed polymers in random environment. Electronic Communications in Probability 9 (2004), 22–25 · p. 23, discussion following Proposition 1 · DOI 10.1214/ECP.v9-1104. Comparison with the journal article. For a transient difference walk, the paragraph after Proposition 1 gives the ordinary second-moment criterion in terms of positive-time meetings. Proposition 1 itself conditions on one of the two walks and gives a sufficient condition for weak disorder. Birkner uses a translation-invariant irreducible walk and assumes all real exponential moments of the disorder are finite. If the normalized weight is constant, the second moment is one even for a recurrent difference walk.

- Matthias Birkner · [A Condition for Weak Disorder for Directed Polymers in Random Environment](https://doi.org/10.1214/ecp.v9-1104) · [Electronic Communications in Probability 9 (2004), 22–25](https://doi.org/10.1214/ecp.v9-1104) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/1104/1104-3654-1-PB.pdf) · [Passage](https://doi.org/10.1214/ECP.v9-1104)

**F. Comets and Q. Liu**. Rate of convergence for polymers in a weak disorder. Comets and Liu, journal §§1.2–2.1, pp. 314–317 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (17)–(19). Pilot comparison. Their simple symmetric walk in d ≥ 3 collects weights at times 0 through n − 1. At length n + 1 their partition function is Wₙ here times an independent initial weight of mean one. Both the second moment and the mean squared error acquire a factor 1 + σ(β)². For their rate comparison the additional restriction λ(2β) − 2λ(β) < (2/d) log(1/π_(d)) is important. Here π_(d) is the positive return probability of the simple walk.

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

## Proof idea

Apply the second-moment bound and the martingale equivalence.

## Lean implementation

The library uses Mathlib conditional expectation and its own martingale results.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/second-moments.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedPointToPlanePartitionFunction_tendsto_L2_of_variance_mul_green_lt_one.json)
