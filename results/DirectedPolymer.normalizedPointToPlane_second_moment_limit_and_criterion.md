# Theorem 4.1 · Sharp second-moment criterion

[Numbered index](../numbers.html#n4.1) · [DP, Theorem 4.1]

Reader’s guide · Second moments and convergence · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.SharpSecondMoments
#check DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion
```

[Dependency map](../maps/DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion.html) · [Text](../maps/DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion.md) · [Data](../maps/DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion.json)

## Mathematical statement

**Assumptions**

Assume the disorder at one site has a finite exponential moment at β. Fix the starting time m and site x. Allow every duration n ≥ 0. No assumption of transience or finite exponential moment at 2β is needed.

For each fixed start let Mₙ = E[Wₙ²] be the second moment after n steps. The sequence is nondecreasing. Its limit and supremum are 1/(1 − σ(β)² G) if σ(β)² G < 1 and infinity if σ(β)² G ≥ 1. Thus the second moments are uniformly bounded in n exactly when σ(β)² G < 1.

## Comparison with the literature

**Different setting**

Song and Zhou prove sufficiency for simple symmetric walk. The library gives both directions and the value of the supremum over durations for general lattice increments. At equality the second moments diverge, which alone does not decide the disorder phase.

**Outstanding reference question**

- Check earlier originals and the journal locations for the later comparisons. No source here is credited with the complete generality of this formula.

[Compare by topic](../comparisons.html#n4.1)

## Setting and notation

- The walk has independent increments with common law p on the integer lattice in dimension d ≥ 1.
- The disorder variables at distinct space-time sites are independent with common probability law ν. Expectations of functions of the field use its probability law P.
- For real β assume E[exp(βω)] is finite at a single site. Define λ(β) = log E[exp(βω)], Y = exp(βω − λ(β)) and σ(β)² = E[(Y − 1)²], allowing infinite variance.
- Two independent reference walks with law p start together at the origin. Write rⱼ for the probability they meet at time j and G for the sum of rⱼ over j ≥ 1. Thus G excludes the initial meeting and may be infinite.
- Starting at time m and site x, Wₙ is the walk average of the product of normalized weights Y at the next n arrivals, with free endpoint. The initial site carries no weight. Mₙ = E[Wₙ²] averages over the field.

## Scope

- The formula is independent of m and x. Take expectations at each fixed start before taking a supremum over durations. The theorem needs no separate proof of measurability for each coordinate. Lean calls the product σ(β)² G by the name ρ. Its expression (1 - ρ)⁻¹ uses truncated subtraction and the extended nonnegative reals.
- At equality the finite-time second moments increase to infinity. This alone does not determine the phase or the second moment of W∞. In the extended nonnegative reals, 0 · ∞ = 0. If σ(β)² = 0, the supremum is one even when G is infinite. W∞ is the almost sure limit of Wₙ.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.SharpSecondMoments.Polymer

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.SharpSecondMoments
```

## Extract the criterion for bounded second moments

Keep only the equivalence from the four conclusions. The projection h.2.2.2 selects the last one.

```lean
import DirectedPolymer.SharpSecondMoments

open MeasureTheory ProbabilityTheory Filter DirectedPolymer
open scoped ENNReal Topology

variable {d : ℕ+} {Ω : Type} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)

example (m : ℕ) (x : LatticeSite d) :
    let W := fun (n : ℕ) (η : Ω) =>
      normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) m (m + n) (Nat.le_add_right m n) x
    (⨆ n : ℕ, ∫⁻ η, (W n η) ^ 2 ∂P) < ⊤ ↔
      normalizedDisorderWeightVariance ν β hExp *
        referenceWalkCollisionGreenFunction p < 1 := by
  have h := normalizedPointToPlane_second_moment_limit_and_criterion
    p ν β hExp P ω hIndep hLaw m x
  exact h.2.2.2
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedPointToPlane_second_moment_limit_and_criterion : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x : LatticeSite d),
  let M : ℕ → ℝ≥0∞ := fun n =>
    ∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m (m + n) (Nat.le_add_right m n) x) ^ 2 ∂P
  let ρ := normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p
  Monotone M ∧ (⨆ n : ℕ, M n) = (1 - ρ)⁻¹ ∧
    Tendsto M atTop (𝓝 (1 - ρ)⁻¹) ∧ ((⨆ n : ℕ, M n) < ⊤ ↔ ρ < 1)
)
```

## Related results

- [Theorem 1.50 · Second-moment criterion via the meeting probability](../results/DirectedPolymer.normalizedPointToPlane_second_moment_iff_meeting_probability.md) · Paths and partition functions
- [Definition 1.3 · Normalized partition function with a free endpoint](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · Paths and partition functions
- [Theorem 5.43 · Second-moment threshold via uniform moment bounds](../results/DirectedPolymer.l2CriticalInverseTemperature_eq_sSup_of_bounded_second_moments.md) · Free energy and critical points
- [Theorem 5.3 · Collision bound at the second-moment threshold](../results/DirectedPolymer.l2CriticalInverseTemperature_endpoint.md) · Free energy and critical points
- [Theorem 4.9 · Finiteness of the variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance.md) · Second moments and convergence
- [Theorem 4.10 · Second moment from the collision count](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_second_moment_eq_collision_moment.md) · Second moments and convergence
- [Theorem 4.13 · Weak disorder under the second-moment condition](../results/DirectedPolymer.normalizedPointToPlane_second_moment_bound_and_weakDisorder.md) · Second moments and convergence
- [Theorem 4.14 · Collision criterion for convergence in L²](../results/DirectedPolymer.normalizedPointToPlane_tendsto_L2_iff_variance_mul_green_lt_one.md) · Second moments and convergence
- [Theorem 4.15 · Second moment of the limit in the L² regime](../results/DirectedPolymer.normalizedPointToPlane_limit_second_moment_of_variance_mul_green_lt_one.md) · Second moments and convergence
- [Theorem 4.16 · Infinite second moment of the limit outside the L² regime in weak disorder](../results/DirectedPolymer.normalizedPointToPlane_limit_second_moment_eq_top_of_weakDisorder.md) · Second moments and convergence
- [Theorem 4.12 · Exact limit of the collision generating function](../results/DirectedPolymer.referenceWalk_collision_moment_monotone_and_iSup.md) · Second moments and convergence
- [Definition 4.6 · Collision Green function](../results/DirectedPolymer.referenceWalkCollisionGreenFunction.md) · Second moments and convergence
- [Definition 4.7 · Variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeightVariance.md) · Second moments and convergence
- [Theorem 4.2 · Bounded second moments and convergence in L²](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_bounded_second_moments_iff_tendsto_L2.md) · Second moments and convergence

## Cite this result

[DP, Theorem 4.1] · `\cite[Theorem~4.1]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 4.1 in the bibliography](../bibliography.html?q=4.1)

- [Matthias Birkner · Discussion following Proposition 1 (Bir04)](../bibliography.html#Bir04-r1)
- [Erwin Bolthausen · [CL17] · §1.2, (3)–(4) and the credit immediately before (9), p. 314, and [5], p. 335 (Bol89)](../bibliography.html#Bol89-sb)
- [Francis Comets, Quansheng Liu · Equations (7)–(11) and Remark 1.2 (CL17)](../bibliography.html#CL17-r1)
- [Francis Comets, Tokuzo Shiga, Nobuo Yoshida · Equation (1.8) and the following discussion (CSY03)](../bibliography.html#CSY03-r1)
- [Francis Comets, Nobuo Yoshida · Theorem A (CY06)](../bibliography.html#thm-a)
- [Clément Cosco, Shuta Nakajima · Condition (L²) and equation (3) (CN21)](../bibliography.html#CN21-r1)
- [Stefan Junk, Hubert Lacoin · (2)–(3), p. 89 and (4) with the following paragraph, p. 91 (JL26a)](../bibliography.html#JL26a-sc)
- [Yakov G. Sinai · Theorems 1 and 3 (Sin95)](../bibliography.html#Sin95-r1)
- [Renming Song, Xian Yin Zhou · Lemma 1 (SZ96)](../bibliography.html#SZ96-r1)

Sinai proves convergence of the series for simple symmetric walk. Song and Zhou prove a sufficient criterion for this walk. Birkner discusses a transient walk criterion. Later statements allow more general walks.

The product may be infinite. Under the strict inequality the geometric series has a finite sum. At equality or above the second moments diverge. The criterion alone makes no assertion about the phase in those cases.

**Earlier primary argument** · Yakov G. Sinai · [A remark concerning random walks with random potentials](https://doi.org/10.4064/fm-147-2-173-180) · [Fundamenta Mathematicae 147(2) (1995), 173–180](https://doi.org/10.4064/fm-147-2-173-180) · [Article text](https://matwbn.icm.edu.pl/ksiazki/fm/fm147/fm14725.pdf#page=3)

Definitions on pp. 173–175, assumption (1), Theorem 1 with proof and Theorem 3, pp. 175–176

For simple symmetric walk, Sinai’s α is the sum of the positive-time meeting probabilities and his λ is the relative variance of the exponential weight. The strict condition is the same. The proof sums the squared norms of orthogonal terms in the future expansion as a geometric series. Theorem 3 gives positivity. The initial site is included in his path weight. The forward series here uses strictly later times.

**Earlier proof** · Renming Song, Xian Yin Zhou · [A remark on diffusion of directed polymers in random environments](https://doi.org/10.1007/bf02175566) · [Journal of Statistical Physics 85(1-2) (1996), 277–289](https://doi.org/10.1007/bf02175566) · Published text

Return-probability identity (2), p. 281. For the sufficient condition and second-moment estimate see Lemma 1 and its proof, pp. 282–283.

For simple symmetric walk in dimension greater than two, sum the contributions of selected meetings. If p is the probability of a positive return, then G = p/(1 − p). Their sufficient condition becomes σ(β)² G < 1. This proves sufficiency in their model.

**Published identity** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf#page=20)

(6.3), p. 1765

Take the real-parameter case of the complex second-moment calculation. The environment average produces one factor per meeting at times 1 through n. The simple walk and moment assumptions are stronger than those used here.

**Classical comparison** · Matthias Birkner · [A Condition for Weak Disorder for Directed Polymers in Random Environment](https://doi.org/10.1214/ecp.v9-1104) · [Electronic Communications in Probability 9 (2004), 22–25](https://doi.org/10.1214/ecp.v9-1104) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/1104/1104-3654-1-PB.pdf#page=2)

p. 23, paragraph following Proposition 1

The ordinary two-walk condition is discussed here for a transient walk. Proposition 1 itself conditions on one path and gives a different sufficient condition.

**Second moment comparison** · Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2)

Published version · §1.2, (3)–(5), (7)–(11), pp. 314–315, and Remark 1.2, p. 316 · arXiv 1605.05108v2 · (7)–(10) and the display after (10), pp. 3–4 · The article and the earlier copy agree on the time convention. The initial meeting is counted in both.

The paper uses simple symmetric walk in dimension at least three. For duration n in the library take duration n + 1 there and divide the second moment by 1 + σ(β)². The initial weight is independent. The display after (10) includes divergence at equality.

**Published threshold comparison** · Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf#page=4)

(2)–(3), p. 89 and (4) with the following paragraph, p. 91

Junk and Lacoin assume all real exponential moments here. They use a non-strict inequality to define a supremum over nonnegative β. A product equal to one still gives divergent second moments at that fixed parameter. The threshold formula also appears as (4) on p. 3 of arXiv 2502.04113v2.

**Simple walk comparison** · Clément Cosco, Shuta Nakajima · [Gaussian fluctuations for the directed polymer partition function in dimension d≥3 and in the whole L2-region](https://doi.org/10.1214/20-aihp1100) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 57(2) (2021), 872–889](https://doi.org/10.1214/20-aihp1100) · [Passage checked in arXiv 1903.00997v2](https://arxiv.org/pdf/1903.00997v2)

pp. 2–3 · (2) and condition (L2) · Use the numbering of arXiv 1903.00997v2 only. The published passage remains to be checked.

For simple symmetric walk in dimension at least three, (L2) cites Comets and Liu. It gives the strict threshold under stronger moment assumptions. The library computes the supremum and limit of the finite-time moments for all lattice step laws. Divergence at equality concerns those moments, even if W∞ vanishes.

**Earlier account** · Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · Published text · [author manuscript dated 24 July 2002](https://www.math.nagoya-u.ac.jp/~noby/pdf/csy.pdf)

Published version · (1.7)–(1.8) and the following discussion, p. 707 · author manuscript dated 24 July 2002 · (1.7)–(1.8) and the following discussion, p. 3 · The cited discussion is on p. 707 in the journal and p. 3 in the author manuscript.

The authors cite Song and Zhou for a sufficient condition in dimension at least three and mention Bolthausen and Sinai. Their q is the escape probability, so the return probability is one minus q. The statement concerns simple symmetric walk.

**Historical lead** · Erwin Bolthausen · [A note on the diffusion of directed polymers in a random environment](https://doi.org/10.1007/bf01218584) · [Communications in Mathematical Physics 123(4) (1989), 529–534](https://doi.org/10.1007/bf01218584) · Indirect reference · original passage unverified

Through Francis Comets, Quansheng Liu · §1.2, (3)–(4) and the credit immediately before (9), p. 314, and [5], p. 335

Comets and Liu attribute the calculation with two independent walks to Bolthausen. The exact limit, the boundary case and the criterion for general increments require further steps.

**Source status** · The preprint locations have been checked in the indicated versions. Published numbering is unconfirmed for those passages. The earlier results marked indirect are described through the cited accounts.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**F. Comets and N. Yoshida**. Directed Polymers in Random Environment are Diffusive at Weak Disorder. Journal, (2.3)–(2.4) and Proposition 3.1, pp. 1751–1752, (3.8), Theorem 3.2 and Lemma 3.3, pp. 1753–1754, and (6.3), p. 1765. Pilot comparison. The two-path calculation in (6.3) counts the times 1 through n. Proposition 3.1 identifies uniform integrability with weak disorder in their model. The comparison is for the simple random walk and an environment with all exponential moments. The library also handles arbitrary step laws and the two-path identity with extended values.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

**F. Comets and Q. Liu**. Rate of convergence for polymers in a weak disorder. Comets and Liu, journal §§1.2–2.1, pp. 314–317 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (17)–(19). Pilot comparison. Their simple symmetric walk in d ≥ 3 collects weights at times 0 through n − 1. At length n + 1 their partition function is Wₙ here times an independent initial weight of mean one. Both the second moment and the mean squared error acquire a factor 1 + σ(β)². For their rate comparison the additional restriction λ(2β) − 2λ(β) < (2/d) log(1/π_(d)) is important. Here π_(d) is the positive return probability of the simple walk.

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

**M. Birkner**. A condition for weak disorder for directed polymers in random environment. Electronic Communications in Probability 9 (2004), 22–25 · p. 23, discussion following Proposition 1 · DOI 10.1214/ECP.v9-1104. Comparison with the journal article. For a transient difference walk, the paragraph after Proposition 1 gives the ordinary second-moment criterion in terms of positive-time meetings. Proposition 1 itself conditions on one of the two walks and gives a sufficient condition for weak disorder. Birkner uses a translation-invariant irreducible walk and assumes all real exponential moments of the disorder are finite. If the normalized weight is constant, the second moment is one even for a recurrent difference walk.

- Matthias Birkner · [A Condition for Weak Disorder for Directed Polymers in Random Environment](https://doi.org/10.1214/ecp.v9-1104) · [Electronic Communications in Probability 9 (2004), 22–25](https://doi.org/10.1214/ecp.v9-1104) · [Article text](https://ftp.gwdg.de/pub/EMIS/journals/EJP-ECP/article/download/1104/1104-3654-1-PB.pdf) · [Passage](https://doi.org/10.1214/ECP.v9-1104)

**S. Junk and H. Lacoin**. Coincidence of critical points for directed polymers for general environments and random walks. Journal, (4), p. 91, Lemma 3.3, p. 97, (25)–(26), p. 98, and §4.3, starting on p. 99. Pilot comparison. The meeting sum starts at one for a general step law. Their definition of the critical parameter takes a supremum over β ≥ 0 using a non-strict inequality. At a fixed β where the product equals one the geometric series diverges. The library considers admissible real β individually, without requiring all exponential moments.

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://doi.org/10.2140/om.2026.3.89)

**C. Cosco and S. Nakajima**. Gaussian fluctuations for the directed polymer partition function for d ≥ 3 and in the whole L²-region. 1903.00997v2 · pp. 2–3, 9–10, 12 and 17 · (2)–(3), (22), Theorem 2.2 (25), (26)–(27), Proposition 3.1 (35) and (39). Derivation checked against arXiv v2. For simple symmetric walk in dimension d ≥ 3 and nonconstant disorder with all exponential moments, fix 0 < β < β₂. The site variance σ(β)² in this guide is κ₂(β) in (27). The authors use σ² in (39) for the fluctuation variance. The first weight in (2) is at time one. Use E[W∞²] = 1/(1 − σ(β)² G) as after (39). In v2 the finite branch of (3) has an extra factor 1 + σ(β)². Its other branch cannot describe W∞ in strong disorder. For the mean squared error Dₙ take expectations in the L¹ convergence in (25) and apply (22). Thus n^((d−2)/2) Dₙ tends to the fluctuation variance times E[W∞²]. The error decays as n^(1−d/2). In v2 the power in (26) has the opposite sign. With Rₙ the sum of meeting probabilities strictly after n, Proposition 3.1 gives a positive limit for n^((d−2)/2) Rₙ. By (39) this limit times σ(β)² E[W∞²] is the fluctuation variance. Division gives Dₙ/Rₙ → σ(β)²/(1 − σ(β)² G)². These comments refer to the preprint.

- Clément Cosco, Shuta Nakajima · [Gaussian fluctuations for the directed polymer partition function in dimension d≥3 and in the whole L2-region](https://doi.org/10.1214/20-aihp1100) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 57(2) (2021), 872–889](https://doi.org/10.1214/20-aihp1100) · [arXiv 1903.00997v2](https://arxiv.org/pdf/1903.00997v2) · [Passage](https://arxiv.org/pdf/1903.00997v2#page=10)

## Proof idea

The assumption on the law of each disorder variable allows us to choose a measurable version. Since there are only countably many coordinates, the two fields agree almost surely at all space-time points simultaneously. By Theorem 4.10, the second moment is the expectation for two independent reference walks of the product of the meeting factors. Each meeting after time zero contributes 1 + σ(β)². Apply the recursion in the proof of Theorem 4.12 with reward σ(β)². The supremum is the sum of a geometric series with ratio σ(β)² G. Monotonicity identifies the limit with the supremum, including when the series diverges.

## Lean implementation

The sharp walk calculation reuses the library’s collision recurrence. The polymer argument adapts earlier work in the library on measurable versions of the random field.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/second-moments.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion.json)
