# Theorem 4.13 · Weak disorder under the second-moment condition

[Numbered index](../numbers.html#n4.13) · [DP, Theorem 4.13]

Reader’s guide · Second moments and convergence · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.CollisionSecondMoments
#check DirectedPolymer.normalizedPointToPlane_second_moment_bound_and_weakDisorder
```

[Dependency map](../maps/DirectedPolymer.normalizedPointToPlane_second_moment_bound_and_weakDisorder.html) · [Text](../maps/DirectedPolymer.normalizedPointToPlane_second_moment_bound_and_weakDisorder.md) · [Data](../maps/DirectedPolymer.normalizedPointToPlane_second_moment_bound_and_weakDisorder.json)

## Mathematical statement

Require measurability of every field coordinate and σ(β)² G < 1. Start at time zero at x. For every n, Mₙ ≤ 1/(1 − σ(β)² G). The real partition functions Wₙ are uniformly integrable and weak disorder holds at x.

## Comparison with the literature

**Deduction**

The second-moment bound implies uniform integrability at the fixed starting site. The martingale limit has mean one, which gives weak disorder by the zero-one law.

**Outstanding reference question**

- Check Bolthausen’s original weak disorder result. The journal account by Comets, Shiga and Yoshida is verified.

[Compare by topic](../comparisons.html#n4.13)

## Setting and notation

- The walk has independent increments with common law p on the integer lattice in dimension d ≥ 1.
- The disorder variables at distinct space-time sites are independent with common probability law ν. Expectations of functions of the field use its probability law P.
- For real β assume E[exp(βω)] is finite at a single site. Define λ(β) = log E[exp(βω)], Y = exp(βω − λ(β)) and σ(β)² = E[(Y − 1)²], allowing infinite variance.
- Two independent reference walks with law p start together at the origin. Write rⱼ for the probability they meet at time j and G for the sum of rⱼ over j ≥ 1. Thus G excludes the initial meeting and may be infinite.
- Starting at time m and site x, Wₙ is the walk average of the product of normalized weights Y at the next n arrivals, with free endpoint. The initial site carries no weight. Mₙ = E[Wₙ²] averages over the field.
- Weak disorder at x means that from time zero at x the limit is almost surely finite and strictly positive.

## Scope

- The bound is uniform in n and x. This is a sufficient condition for weak disorder. The theorem does not give a converse for the phase.
- In the Lean declaration the measurability assumption hMeas precedes hIndep and hLaw. The sharp second-moment equivalence has no hMeas argument.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.CollisionSecondMoments.SecondMomentWeakDisorderCriterion

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.CollisionSecondMoments
```

## Deduce weak disorder at a chosen site

This version asks for hMeas separately. The last part of its conclusion is the desired proposition.

```lean
import DirectedPolymer.CollisionSecondMoments

open MeasureTheory ProbabilityTheory Filter DirectedPolymer
open scoped ENNReal Topology

variable {d : ℕ+} {Ω : Type} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)

example (x : LatticeSite d) (hMeas : ∀ j, Measurable (ω j))
    (hSmall : normalizedDisorderWeightVariance ν β hExp *
      referenceWalkCollisionGreenFunction p < 1) :
    WeakDisorder p ν β hExp P ω x := by
  obtain ⟨_, _, hWeak⟩ :=
    normalizedPointToPlane_second_moment_bound_and_weakDisorder
      p ν β hExp P ω hMeas hIndep hLaw hSmall x
  exact hWeak
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedPointToPlane_second_moment_bound_and_weakDisorder : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hMeas : ∀ j, Measurable (ω j))
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hSmall : normalizedDisorderWeightVariance ν β hExp *
    referenceWalkCollisionGreenFunction p < 1) (x : LatticeSite d),
  let W : ℕ → Ω → ℝ≥0∞ := fun n η =>
    normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 n (Nat.zero_le n) x
  (∀ n : ℕ, (∫⁻ η, (W n η) ^ 2 ∂P) ≤
    (1 - normalizedDisorderWeightVariance ν β hExp *
      referenceWalkCollisionGreenFunction p)⁻¹) ∧
  UniformIntegrable (fun n : ℕ => fun η : Ω => (W n η).toReal) 1 P ∧
  WeakDisorder p ν β hExp P ω x
)
```

## Related results

- [Theorem 3.2 · Uniform integrability criterion for weak disorder](../results/DirectedPolymer.disorderPhases_iff_uniformIntegrable.md) · Martingales and disorder phases
- [Theorem 3.3 · Weak disorder below the critical point](../results/DirectedPolymer.weakDisorder_of_lt_criticalInverseTemperature.md) · Martingales and disorder phases
- [Theorem 4.10 · Second moment from the collision count](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_second_moment_eq_collision_moment.md) · Second moments and convergence
- [Theorem 4.11 · Geometric bound on exponential moments of the collision count](../results/DirectedPolymer.referenceWalk_collision_moment_le_of_variance_mul_green_lt_one.md) · Second moments and convergence
- [Theorem 4.16 · Infinite second moment of the limit outside the L² regime in weak disorder](../results/DirectedPolymer.normalizedPointToPlane_limit_second_moment_eq_top_of_weakDisorder.md) · Second moments and convergence
- [Theorem 4.3 · Uniform second-moment bounds at small inverse temperature](../results/DirectedPolymer.normalizedPointToPlane_uniform_small_beta_and_weakDisorder.md) · Second moments and convergence
- [Theorem 4.1 · Sharp second-moment criterion](../results/DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion.md) · Second moments and convergence
- [Theorem 4.2 · Bounded second moments and convergence in L²](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_bounded_second_moments_iff_tendsto_L2.md) · Second moments and convergence

## Cite this result

[DP, Theorem 4.13] · `\cite[Theorem~4.13]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 4.13 in the bibliography](../bibliography.html?q=4.13)

- [Matthias Birkner · Discussion following Proposition 1 (Bir04)](../bibliography.html#Bir04-r1)
- [Erwin Bolthausen · [CSY03] · Discussion after (1.8), p. 707, and bibliography, p. 722 (Bol89)](../bibliography.html#Bol89-sc)
- [Francis Comets, Tokuzo Shiga, Nobuo Yoshida · Equation (1.8) and the following discussion (CSY03)](../bibliography.html#CSY03-r1)
- [Francis Comets, Nobuo Yoshida · Theorem A (CY06)](../bibliography.html#thm-a)
- [Stefan Junk, Hubert Lacoin · (2)–(3), p. 89 and (4) with the following paragraph, p. 91 (JL26a)](../bibliography.html#JL26a-sc)
- [Yakov G. Sinai · Theorems 1 and 3 (Sin95)](../bibliography.html#Sin95-r1)
- [Renming Song, Xian Yin Zhou · Lemma 1 (SZ96)](../bibliography.html#SZ96-r1)

Earlier results for simple symmetric walk include Sinai (1995) and Song and Zhou (1996). Comets, Shiga and Yoshida cite earlier related work.

The bound is uniform over durations. It proves weak disorder at the given start. Failure of the bound gives no conclusion about the phase.

**Earlier proof** · Renming Song, Xian Yin Zhou · [A remark on diffusion of directed polymers in random environments](https://doi.org/10.1007/bf02175566) · [Journal of Statistical Physics 85(1-2) (1996), 277–289](https://doi.org/10.1007/bf02175566) · Published text

Return-probability identity (2), p. 281. For the sufficient condition and second-moment estimate see Lemma 1 and its proof, pp. 282–283.

For simple symmetric walk in dimension greater than two, sum the contributions of selected meetings. If p is the probability of a positive return, then G = p/(1 − p). Their sufficient condition becomes σ(β)² G < 1. This proves sufficiency in their model.

**Classical comparison** · Matthias Birkner · [A Condition for Weak Disorder for Directed Polymers in Random Environment](https://doi.org/10.1214/ecp.v9-1104) · [Electronic Communications in Probability 9 (2004), 22–25](https://doi.org/10.1214/ecp.v9-1104) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/1104/1104-3654-1-PB.pdf#page=2)

p. 23, paragraph following Proposition 1

The ordinary two-walk condition is discussed here for a transient walk. Proposition 1 itself conditions on one path and gives a different sufficient condition.

**Published equivalence** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf#page=6)

Proposition 3.1, (a1) and (b1), p. 1751

Positivity of the limit and uniform integrability are equivalent in the simple symmetric model. The paper assumes exponential moments at all real parameters.

**Published threshold comparison** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf#page=4)

(2)–(3), p. 89 and (4) with the following paragraph, p. 91

Junk and Lacoin assume all real exponential moments here. They use a non-strict inequality to define a supremum over nonnegative β. A product equal to one still gives divergent second moments at that fixed parameter. The threshold formula also appears as (4) on p. 3 of arXiv 2502.04113v2.

**Strict second-moment condition for simple symmetric walk** · Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · Published text · [author manuscript dated 24 July 2002](https://www.math.nagoya-u.ac.jp/~noby/pdf/csy.pdf)

Published version · (1.7)–(1.8) and the following discussion, p. 707 · author manuscript dated 24 July 2002 · (1.7)–(1.8) and the following discussion, p. 3 · The cited discussion is on p. 707 in the journal and p. 3 in the author manuscript.

For simple symmetric walk in dimension at least three with nonconstant disorder and all exponential moments, (1.8) and the following paragraph identify the strict second-moment condition. Their q is the probability of no positive return. The return probability 1 − q equals the probability of a further meeting of two independent walks started together. Pair successive steps of the simple walk and use the fact that returns occur only at even times. The authors cite Song and Zhou for sufficiency and discuss Bolthausen and Sinai.

**Historical lead** · Erwin Bolthausen · [A note on the diffusion of directed polymers in a random environment](https://doi.org/10.1007/bf01218584) · [Communications in Mathematical Physics 123(4) (1989), 529–534](https://doi.org/10.1007/bf01218584) · Indirect reference · original passage unverified

Through Francis Comets, Tokuzo Shiga, Nobuo Yoshida · Discussion after (1.8), p. 707, and bibliography, p. 722

Comets, Shiga and Yoshida mention Bolthausen and Sinai for related weak disorder results. The explicit bound uniform in duration for general increments needs its own comparison.

**Earlier primary argument** · Yakov G. Sinai · [A remark concerning random walks with random potentials](https://doi.org/10.4064/fm-147-2-173-180) · [Fundamenta Mathematicae 147(2) (1995), 173–180](https://doi.org/10.4064/fm-147-2-173-180) · [Article text](https://matwbn.icm.edu.pl/ksiazki/fm/fm147/fm14725.pdf#page=3)

Definitions on pp. 173–175, assumption (1), Theorem 1 with proof and Theorem 3, pp. 175–176

For simple symmetric walk, Sinai’s α is the sum of the positive-time meeting probabilities and his λ is the relative variance of the exponential weight. The strict condition is the same. The proof sums the squared norms of orthogonal terms in the future expansion as a geometric series. Theorem 3 gives positivity. The initial site is included in his path weight. The forward series here uses strictly later times.

**Source status** · The earlier results marked indirect are described through the cited accounts.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**M. Birkner**. A condition for weak disorder for directed polymers in random environment. Electronic Communications in Probability 9 (2004), 22–25 · p. 23, discussion following Proposition 1 · DOI 10.1214/ECP.v9-1104. Comparison with the journal article. For a transient difference walk, the paragraph after Proposition 1 gives the ordinary second-moment criterion in terms of positive-time meetings. Proposition 1 itself conditions on one of the two walks and gives a sufficient condition for weak disorder. Birkner uses a translation-invariant irreducible walk and assumes all real exponential moments of the disorder are finite. If the normalized weight is constant, the second moment is one even for a recurrent difference walk.

- Matthias Birkner · [A Condition for Weak Disorder for Directed Polymers in Random Environment](https://doi.org/10.1214/ecp.v9-1104) · [Electronic Communications in Probability 9 (2004), 22–25](https://doi.org/10.1214/ecp.v9-1104) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/1104/1104-3654-1-PB.pdf) · [Passage](https://doi.org/10.1214/ECP.v9-1104)

**F. Comets and N. Yoshida**. Directed Polymers in Random Environment are Diffusive at Weak Disorder. Journal, (2.3)–(2.4) and Proposition 3.1, pp. 1751–1752, (3.8), Theorem 3.2 and Lemma 3.3, pp. 1753–1754, and (6.3), p. 1765. Pilot comparison. The two-path calculation in (6.3) counts the times 1 through n. Proposition 3.1 identifies uniform integrability with weak disorder in their model. The comparison is for the simple random walk and an environment with all exponential moments. The library also handles arbitrary step laws and the two-path identity with extended values.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

**S. Junk and H. Lacoin**. Coincidence of critical points for directed polymers for general environments and random walks. Journal, (4), p. 91, Lemma 3.3, p. 97, (25)–(26), p. 98, and §4.3, starting on p. 99. Pilot comparison. The meeting sum starts at one for a general step law. Their definition of the critical parameter takes a supremum over β ≥ 0 using a non-strict inequality. At a fixed β where the product equals one the geometric series diverges. The library considers admissible real β individually, without requiring all exponential moments.

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://doi.org/10.2140/om.2026.3.89)

## Proof idea

Combine the two-path identity with the geometric bound. Uniform integrability of the martingale then gives weak disorder.

## Lean implementation

The collision identities and two-path integration are part of the library’s own development. The geometric estimate is reused in the sharp criterion.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/second-moments.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedPointToPlane_second_moment_bound_and_weakDisorder.json)
