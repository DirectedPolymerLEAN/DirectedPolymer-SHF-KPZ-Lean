# Theorem 4.16 · Infinite second moment of the limit outside the L² regime in weak disorder

[Numbered index](../numbers.html#n4.16) · [DP, Theorem 4.16]

Reader’s guide · Second moments and convergence · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.PredictiveOverlapAndSecondMoments
#check DirectedPolymer.normalizedPointToPlane_limit_second_moment_eq_top_of_weakDisorder
```

[Dependency map](../maps/DirectedPolymer.normalizedPointToPlane_limit_second_moment_eq_top_of_weakDisorder.html) · [Text](../maps/DirectedPolymer.normalizedPointToPlane_limit_second_moment_eq_top_of_weakDisorder.md) · [Data](../maps/DirectedPolymer.normalizedPointToPlane_limit_second_moment_eq_top_of_weakDisorder.json)

## Mathematical statement

Fix x. Assume weak disorder at x from time zero and σ(β)² G ≥ 1. For every fixed initial time m at x, E[W∞²] = ∞.

## Comparison with the literature

**Deduction**

In weak disorder the martingale is uniformly integrable. A square-integrable limit would bound all finite-time second moments by conditional Jensen.

**Outstanding reference question**

- Check the passage in the published edition before quoting its numbering there.

[Compare by topic](../comparisons.html#n4.16)

## Setting and notation

- The walk has independent increments with common law p on the integer lattice in dimension d ≥ 1.
- The disorder variables at distinct space-time sites are independent with common probability law ν. Expectations of functions of the field use its probability law P.
- For real β assume E[exp(βω)] is finite at a single site. Define λ(β) = log E[exp(βω)], Y = exp(βω − λ(β)) and σ(β)² = E[(Y − 1)²], allowing infinite variance.
- Two independent reference walks with law p start together at the origin. Write rⱼ for the probability they meet at time j and G for the sum of rⱼ over j ≥ 1. Thus G excludes the initial meeting and may be infinite.
- Starting at time m and site x, Wₙ is the walk average of the product of normalized weights Y at the next n arrivals, with free endpoint. The initial site carries no weight. Mₙ = E[Wₙ²] averages over the field.
- W∞ denotes the almost sure limit for the same start. Lean uses the lower limit in the shifted field, and real representatives for L².
- Weak disorder at x means that from time zero at x the limit is almost surely finite and strictly positive.

## Scope

- The hypothesis of weak disorder is essential to this argument. Divergence of Mₙ alone does not permit passing to the second moment of the almost sure limit.
- The hypothesis concerns weak disorder at x from time zero. The conclusion applies at the same site after every fixed time shift m.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.PredictiveOverlapAndSecondMoments.B3

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.PredictiveOverlapAndSecondMoments
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedPointToPlane_limit_second_moment_eq_top_of_weakDisorder : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m : ℕ) (x : LatticeSite d)
  (hWeak : WeakDisorder p ν β hExp P ω x)
  (hLarge : 1 ≤ normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p),
  let Wlim : Ω → ℝ≥0∞ := fun η =>
    normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
      (environmentShift m 0 (fun j => ω j η)) x
  (∫⁻ η, (Wlim η) ^ 2 ∂P) = ⊤
)
```

## Related results

- [Theorem 4.13 · Weak disorder under the second-moment condition](../results/DirectedPolymer.normalizedPointToPlane_second_moment_bound_and_weakDisorder.md) · Second moments and convergence
- [Theorem 4.14 · Collision criterion for convergence in L²](../results/DirectedPolymer.normalizedPointToPlane_tendsto_L2_iff_variance_mul_green_lt_one.md) · Second moments and convergence
- [Theorem 4.15 · Second moment of the limit in the L² regime](../results/DirectedPolymer.normalizedPointToPlane_limit_second_moment_of_variance_mul_green_lt_one.md) · Second moments and convergence
- [Theorem 4.1 · Sharp second-moment criterion](../results/DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion.md) · Second moments and convergence

## Cite this result

[DP, Theorem 4.16] · `\cite[Theorem~4.16]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 4.16 in the bibliography](../bibliography.html?q=4.16)

- [Francis Comets, Quansheng Liu · §1.2, (3)–(5), (7)–(11), pp. 314–315, and Remark 1.2, p. 316 (CL17)](../bibliography.html#CL17-sc)
- [Francis Comets, Nobuo Yoshida · Theorem A and (6.3) (CY06)](../bibliography.html#r-sec)
- [Clément Cosco, Shuta Nakajima · Condition (L²) and equation (3) (CN21)](../bibliography.html#CN21-r1)

Under weak disorder the martingale is uniformly integrable. If its limit were square integrable, conditional Jensen would give a uniform second-moment bound at finite times. That contradicts divergence at or above the threshold.

**Comparison** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

(6.3), p. 1765

Check the simple symmetric reference law and the moment assumptions before transferring a result.

**Martingale comparison** · Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2)

Published version · §1.2, (3)–(5), (7)–(11), pp. 314–315, and Remark 1.2, p. 316 · arXiv 1605.05108v2 · pp. 2–6 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (18)–(19) · The article and the earlier copy agree on the time convention. The initial meeting is counted in both.

The paper uses the strict second-moment condition for simple symmetric walk. Bounded second moments imply convergence in mean square. Statements about the limit outside that range require a separate argument.

**Limit of the partition function outside the second-moment region** · Clément Cosco, Shuta Nakajima · [Gaussian fluctuations for the directed polymer partition function in dimension d≥3 and in the whole L2-region](https://doi.org/10.1214/20-aihp1100) · [Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 57(2) (2021), 872–889](https://doi.org/10.1214/20-aihp1100) · [Passage checked in arXiv 1903.00997v2](https://arxiv.org/pdf/1903.00997v2)

pp. 2–3 · disorder dichotomy, condition (L2) and (3) · Use the numbering of arXiv 1903.00997v2 only. The published passage remains to be checked.

The argument in v2 proceeds inside the strict second-moment region. The “else” branch of (3) cannot apply to the limit in strong disorder, when W∞ = 0 almost surely. The library assumes weak disorder and uses the conditional expectation of the limit, including at equality.

**Source status** · The preprint locations have been checked in the indicated versions. Published numbering is unconfirmed for those passages.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**F. Comets and N. Yoshida**. Directed Polymers in Random Environment are Diffusive at Weak Disorder. Journal, (2.3)–(2.4) and Proposition 3.1, pp. 1751–1752, (3.8), Theorem 3.2 and Lemma 3.3, pp. 1753–1754, and (6.3), p. 1765. Pilot comparison. The two-path calculation in (6.3) counts the times 1 through n. Proposition 3.1 identifies uniform integrability with weak disorder in their model. The comparison is for the simple random walk and an environment with all exponential moments. The library also handles arbitrary step laws and the two-path identity with extended values.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

**S. Junk and H. Lacoin**. Coincidence of critical points for directed polymers for general environments and random walks. Journal, (4), p. 91, Lemma 3.3, p. 97, (25)–(26), p. 98, and §4.3, starting on p. 99. Pilot comparison. The meeting sum starts at one for a general step law. Their definition of the critical parameter takes a supremum over β ≥ 0 using a non-strict inequality. At a fixed β where the product equals one the geometric series diverges. The library considers admissible real β individually, without requiring all exponential moments.

- Stefan Junk, Hubert Lacoin · [Coincidence of critical points for directed polymers for general environments and random walks](https://doi.org/10.2140/om.2026.3.89) · [Orbita Mathematicae 3(1) (2026), 89–125](https://doi.org/10.2140/om.2026.3.89) · [arXiv 2502.04113v2](https://arxiv.org/pdf/2502.04113v2) · [Article text](https://msp.org/om/2026/3-1/om-v3-n1-p03-s.pdf) · [Passage](https://doi.org/10.2140/om.2026.3.89)

## Proof idea

Use uniform integrability under weak disorder. A square-integrable limit would bound the second moments of its conditional expectations.

## Lean implementation

The library combines earlier formalizations of martingales, sharp second moments and weak disorder.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/second-moments.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedPointToPlane_limit_second_moment_eq_top_of_weakDisorder.json)
