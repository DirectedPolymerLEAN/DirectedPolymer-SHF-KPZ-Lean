# Theorem 4.10 · Second moment from the collision count

[Numbered index](../numbers.html#n4.10) · [DP, Theorem 4.10]

Reader’s guide · Second moments and convergence · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.CollisionSecondMoments
#check DirectedPolymer.normalizedPointToPlanePartitionFunction_second_moment_eq_collision_moment
```

[Dependency map](../maps/DirectedPolymer.normalizedPointToPlanePartitionFunction_second_moment_eq_collision_moment.html) · [Text](../maps/DirectedPolymer.normalizedPointToPlanePartitionFunction_second_moment_eq_collision_moment.md) · [Data](../maps/DirectedPolymer.normalizedPointToPlanePartitionFunction_second_moment_eq_collision_moment.json)

## Mathematical statement

**Assumptions**

Fix 0 ≤ m ≤ n and x. Require measurability of every field coordinate.

The second moment equals the expectation over the two walks of (1 + σ(β)²) raised to the number of meetings in steps 1 through n − m. Both sides may be infinite.

## Comparison with the literature

**Choice of convention**

The two-walk calculation begins at the first arrival. Counting an additional initial weight, as in Comets and Liu, changes the second moment.

**Outstanding reference question**

- The journal convention is verified. Check Bolthausen’s original statement and hypotheses.

[Compare by topic](../comparisons.html#n4.10)

## Setting and notation

- The walk has independent increments with common law p on the integer lattice in dimension d ≥ 1.
- The disorder variables at distinct space-time sites are independent with common probability law ν. Expectations of functions of the field use its probability law P.
- For real β assume E[exp(βω)] is finite at a single site. Define λ(β) = log E[exp(βω)], Y = exp(βω − λ(β)) and σ(β)² = E[(Y − 1)²], allowing infinite variance.
- Two independent reference walks with law p start together at the origin. Write rⱼ for the probability they meet at time j and G for the sum of rⱼ over j ≥ 1. Thus G excludes the initial meeting and may be infinite.
- Here m and n are times. Use the walk average of the product of Y over the n − m arrivals, with a free endpoint. L counts meetings at strictly positive steps up to the given duration.

## Scope

- The reference paths start together. An empty interval contributes one. The literature comparisons use more restrictive moment or walk assumptions.
- For m = n the product is empty. For m < n, the first weight is at time m + 1.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.CollisionSecondMoments.PartitionFunctionSecondMoment

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.CollisionSecondMoments
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedPointToPlanePartitionFunction_second_moment_eq_collision_moment : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hMeas : ∀ j, Measurable (ω j))
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d),
  (∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m n hmn x) ^ 2 ∂P) =
    ∑' a : PathIncrements d (n - m), ∑' b : PathIncrements d (n - m),
      referencePathProbability p a * referencePathProbability p b *
        (1 + normalizedDisorderWeightVariance ν β hExp) ^
          pathCollisionLocalTime (n - m) a b
)
```

## Related results

- [Definition 4.4 · Collision count at positive times](../results/DirectedPolymer.pathCollisionLocalTime.md) · Second moments and convergence
- [Theorem 4.9 · Finiteness of the variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance.md) · Second moments and convergence
- [Theorem 4.12 · Exact limit of the collision generating function](../results/DirectedPolymer.referenceWalk_collision_moment_monotone_and_iSup.md) · Second moments and convergence
- [Theorem 4.1 · Sharp second-moment criterion](../results/DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion.md) · Second moments and convergence

## Cite this result

[DP, Theorem 4.10] · `\cite[Theorem~4.10]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 4.10 in the bibliography](../bibliography.html?q=4.10)

- [Q. Berger · Proposition 3.2 (Ber26)](../bibliography.html#Ber26-r1)
- [Erwin Bolthausen · Two-walk calculation reported by Comets and Liu (Bol89)](../bibliography.html#Bol89-r2)
- [Francis Comets, Quansheng Liu · Equations (7)–(11) and Remark 1.2 (CL17)](../bibliography.html#CL17-r1)
- [Francis Comets, Nobuo Yoshida · Equation (6.3), in the proof of Proposition 6.1 (CY06)](../bibliography.html#collision)
- [Renming Song, Xian Yin Zhou · Lemma 1 (SZ96)](../bibliography.html#SZ96-r1)

Two independent walks use the same field. At each common arrival the environment average gives the second moment of one normalized weight. Comets and Liu credit the calculation to Bolthausen. Their convention counts the initial meeting. The library starts at the first arrival.

Two independent walks use the same field. At each common arrival the environment average gives the second moment of one normalized weight. Comets and Liu credit the calculation to Bolthausen. Their convention counts the initial meeting. The library starts at the first arrival.

**Published identity** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf#page=20)

(6.3), p. 1765

Take the real-parameter case of the complex second-moment calculation. The environment average produces one factor per meeting at times 1 through n. The simple walk and moment assumptions are stronger than those used here.

**Earlier proof** · Renming Song, Xian Yin Zhou · [A remark on diffusion of directed polymers in random environments](https://doi.org/10.1007/bf02175566) · [Journal of Statistical Physics 85(1-2) (1996), 277–289](https://doi.org/10.1007/bf02175566) · Published text

Return-probability identity (2), p. 281. For the sufficient condition and second-moment estimate see Lemma 1 and its proof, pp. 282–283.

For simple symmetric walk in dimension greater than two, sum the contributions of selected meetings. If p is the probability of a positive return, then G = p/(1 − p). Their sufficient condition becomes σ(β)² G < 1. This proves sufficiency in their model.

**Second moment comparison** · Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2)

Published version · §1.2, (3)–(5), (7)–(11), pp. 314–315, and Remark 1.2, p. 316 · arXiv 1605.05108v2 · (7)–(10) and the display after (10), pp. 3–4 · The article and the earlier copy agree on the time convention. The initial meeting is counted in both.

The paper uses simple symmetric walk in dimension at least three. For duration n in the library take duration n + 1 there and divide the second moment by 1 + σ(β)². The initial weight is independent. The display after (10) includes divergence at equality.

**Expository comparison** · Q. Berger · [Random polymers in random environment: an introduction to disordered systems](https://www.math.univ-paris13.fr/~quentin.berger/documents/Disordered-Polymers.pdf) · [Lecture notes of 16 April 2026](https://www.math.univ-paris13.fr/~quentin.berger/documents/Disordered-Polymers.pdf) · [Article text](https://www.math.univ-paris13.fr/~quentin.berger/documents/Disordered-Polymers.pdf#page=48)

Proposition 3.2 and (3.4), p. 44. Continuation on p. 45

Use the variance in the proposition. Equation (3.4) prints a single subtraction of the log moment, but both paths have been normalized. The exponent is λ(2β) − 2λ(β). The geometric law at the top of p. 45 requires transience, even though the line repeats the recurrent case.

**Historical lead** · Erwin Bolthausen · [A note on the diffusion of directed polymers in a random environment](https://doi.org/10.1007/bf01218584) · [Communications in Mathematical Physics 123(4) (1989), 529–534](https://doi.org/10.1007/bf01218584) · Indirect reference · original passage unverified

Through Francis Comets, Quansheng Liu · §1.2, (3)–(4) and the credit immediately before (9), p. 314, and [5], p. 335

Comets and Liu credit the calculation with two independent walks to Bolthausen. They count times 0 through n − 1. Here only positive arrival times count and the second moment may be infinite.

**Source status** · The earlier results marked indirect are described through the cited accounts.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**F. Comets and N. Yoshida**. Directed Polymers in Random Environment are Diffusive at Weak Disorder. Journal, (2.3)–(2.4) and Proposition 3.1, pp. 1751–1752, (3.8), Theorem 3.2 and Lemma 3.3, pp. 1753–1754, and (6.3), p. 1765. Pilot comparison. The two-path calculation in (6.3) counts the times 1 through n. Proposition 3.1 identifies uniform integrability with weak disorder in their model. The comparison is for the simple random walk and an environment with all exponential moments. The library also handles arbitrary step laws and the two-path identity with extended values.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

**F. Comets and Q. Liu**. Rate of convergence for polymers in a weak disorder. Comets and Liu, journal §§1.2–2.1, pp. 314–317 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (17)–(19). Pilot comparison. Their simple symmetric walk in d ≥ 3 collects weights at times 0 through n − 1. At length n + 1 their partition function is Wₙ here times an independent initial weight of mean one. Both the second moment and the mean squared error acquire a factor 1 + σ(β)². For their rate comparison the additional restriction λ(2β) − 2λ(β) < (2/d) log(1/π_(d)) is important. Here π_(d) is the positive return probability of the simple walk.

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

**Q. Berger**. Random polymers in random environment: an introduction to disordered systems. Lecture notes dated 16 April 2026 · pp. 44–45 · proof of Proposition 3.2, (3.4). Pilot comparison. Background only. In the expansion of the square, each of the two normalized path factors contributes one copy of λ(β) per step. Read the single subtraction in the exponential in (3.4) with care. The meeting factor requires subtracting 2λ(β) in total per step. The comparison here relies on the direct two-path calculation.

- Q. Berger · [Random polymers in random environment: an introduction to disordered systems](https://www.math.univ-paris13.fr/~quentin.berger/documents/Disordered-Polymers.pdf) · [Lecture notes of 16 April 2026](https://www.math.univ-paris13.fr/~quentin.berger/documents/Disordered-Polymers.pdf) · [Passage](https://www.math.univ-paris13.fr/~quentin.berger/documents/Disordered-Polymers.pdf#page=48)

## Proof idea

Expand the square with two independent paths. Distinct sites contribute one on average. At each meeting the factor is E[Y²].

## Lean implementation

The collision identities and two-path integration are part of the library’s own development. The geometric estimate is reused in the sharp criterion.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/second-moments.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedPointToPlanePartitionFunction_second_moment_eq_collision_moment.json)
