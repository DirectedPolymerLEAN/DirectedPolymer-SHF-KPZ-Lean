# Theorem 3.2 · Uniform integrability criterion for weak disorder

[Numbered index](../numbers.html#n3.2) · [DP, Theorem 3.2]

Reader’s guide · Martingales and disorder phases · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.DisorderPhases
#check DirectedPolymer.disorderPhases_iff_uniformIntegrable
```

[Dependency map](../maps/DirectedPolymer.disorderPhases_iff_uniformIntegrable.html) · [Text](../maps/DirectedPolymer.disorderPhases_iff_uniformIntegrable.md) · [Data](../maps/DirectedPolymer.disorderPhases_iff_uniformIntegrable.json)

## Mathematical statement

**Assumptions**

Work from time zero at a fixed site with admissible β and a measurable independent field of common law ν.

Weak disorder is equivalent to uniform integrability of the normalized partition functions over all durations. Strong disorder is equivalent to failure of uniform integrability.

## Comparison with the literature

**Different setting**

The phase comparison uses a fixed starting site and an admissible parameter for arbitrary lattice increments. The zero-one law identifies the complementary phase.

**Outstanding reference question**

- Compare the martingale dichotomy with the 1989 paper.

[Compare by topic](../comparisons.html#n3.2)

## Setting and notation

- In the exponential model ν is the one-site law. An admissible β has finite E[exp(βω)]. Write λ(β) = log E[exp(βω)] and Y = exp(βω − λ(β)) for a normalized weight.
- Wₙ is the normalized partition function over n arrivals from the specified start, with free endpoint. Expectations of Wₙ are taken over the field. W∞ denotes its limit when it exists. Lean uses a lower limit.
- Weak disorder means an almost surely positive finite limit from time zero at the indicated site. Strong disorder means the limit is zero almost surely.

## Scope

- Uniform integrability concerns the entire family indexed by duration. Almost sure finiteness of the limit alone does not give it.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.DisorderPhases.DisorderPhasesUniformIntegrability

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.DisorderPhases
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem disorderPhases_iff_uniformIntegrable : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hMeas : ∀ j, Measurable (ω j))
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  (WeakDisorder p ν β hExp P ω x ↔
    UniformIntegrable (fun n : ℕ => fun η : Ω => (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 n (Nat.zero_le n) x).toReal) 1 P) ∧
  (StrongDisorder p ν β hExp P ω x ↔
    ¬ UniformIntegrable (fun n : ℕ => fun η : Ω => (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 n (Nat.zero_le n) x).toReal) 1 P)
)
```

## Related results

- [Theorem 4.13 · Weak disorder under the second-moment condition](../results/DirectedPolymer.normalizedPointToPlane_second_moment_bound_and_weakDisorder.md) · Second moments and convergence
- [Theorem 4.2 · Bounded second moments and convergence in L²](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_bounded_second_moments_iff_tendsto_L2.md) · Second moments and convergence
- [Theorem 3.7 · Reduction of both disorder phases to the origin in the product environment](../results/DirectedPolymer.disorderPhases_iff_canonical.md) · Martingales and disorder phases
- [Definition 3.1 · Weak disorder](../results/DirectedPolymer.WeakDisorder.md) · Martingales and disorder phases
- [Definition 3.13 · Strong disorder](../results/DirectedPolymer.StrongDisorder.md) · Martingales and disorder phases
- [Theorem 3.23 · Uniform integrability and preservation of the mean](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_uniformIntegrable_iff.md) · Martingales and disorder phases
- [Theorem 3.19 · Zero-one law for weak disorder](../results/DirectedPolymer.disorder_zero_one_law.md) · Martingales and disorder phases
- [Theorem 3.20 · Invariance of the phase under shifts](../results/DirectedPolymer.disorderPhases_environmentShift.md) · Martingales and disorder phases

## Cite this result

[DP, Theorem 3.2] · `\cite[Theorem~3.2]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 3.2 in the bibliography](../bibliography.html?q=3.2)

- [Erwin Bolthausen · [CY06] · p. 1748, text before (1.3), and [5], p. 1769 (Bol89)](../bibliography.html#Bol89-sa)
- [Philippe Carmona, Yueyun Hu · Proposition 5.1, equations (5.1)–(5.2) and (5.5) (CH02)](../bibliography.html#CH02-r2)
- [Francis Comets, Tokuzo Shiga, Nobuo Yoshida · (1.6)–(1.7), p. 707 (CSY03)](../bibliography.html#CSY03-se)
- [Francis Comets, Nobuo Yoshida · Proposition 3.1 (CY06)](../bibliography.html#prop-3-1)

Carmona and Hu treat the case of Gaussian disorder. Comets and Yoshida give the uniform integrability formulation for their general disorder law.

The library allows arbitrary increments, a fixed starting site and a single admissible parameter. The zero-one law also identifies the complementary phase.

**Earlier result for Gaussian disorder** · Philippe Carmona, Yueyun Hu · [On the partition function of a directed polymer in a Gaussian random environment](https://doi.org/10.1007/s004400200213) · [Probability Theory and Related Fields 124(3) (2002), 431–457](https://doi.org/10.1007/s004400200213) · [Article text](https://link.springer.com/content/pdf/10.1007/s004400200213.pdf#page=14)

Proposition 5.1, (5.1)–(5.2), p. 444

For simple symmetric walk in standard Gaussian disorder at positive inverse temperature, Carmona and Hu relate positivity of the limit to convergence in mean. For this mean-one martingale, convergence in mean is equivalent to uniform integrability.

**Published equivalence** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf#page=6)

Proposition 3.1, (a1) and (b1), p. 1751

Positivity of the limit and uniform integrability are equivalent in the simple symmetric model. The paper assumes exponential moments at all real parameters.

**Zero-one law** · Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · Published text · [author manuscript dated 24 July 2002](https://www.math.nagoya-u.ac.jp/~noby/pdf/csy.pdf)

Published version · (1.6)–(1.7), p. 707 · author manuscript dated 24 July 2002 · (1.6)–(1.7), p. 3 · The cited discussion is on p. 707 in the journal and p. 3 in the author manuscript.

This passage gives the dichotomy for the martingale limit. Compare Comets and Yoshida for equivalence with uniform integrability.

**Historical lead** · Erwin Bolthausen · [A note on the diffusion of directed polymers in a random environment](https://doi.org/10.1007/bf01218584) · [Communications in Mathematical Physics 123(4) (1989), 529–534](https://doi.org/10.1007/bf01218584) · Indirect reference · original passage unverified

Through Francis Comets, Nobuo Yoshida · p. 1748, text before (1.3), and [5], p. 1769

The credit to Bolthausen concerns the zero-one alternative. The equivalence with uniform integrability needs a separate argument identifying the mean of the limit.

**Source status** · The earlier results marked indirect are described through the cited accounts.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**F. Comets and N. Yoshida**. Directed Polymers in Random Environment are Diffusive at Weak Disorder. Journal, (2.3)–(2.4) and Proposition 3.1, pp. 1751–1752, (3.8), Theorem 3.2 and Lemma 3.3, pp. 1753–1754, and (6.3), p. 1765. Pilot comparison. The two-path calculation in (6.3) counts the times 1 through n. Proposition 3.1 identifies uniform integrability with weak disorder in their model. The comparison is for the simple random walk and an environment with all exponential moments. The library also handles arbitrary step laws and the two-path identity with extended values. Theorem 3.2 gives the phase comparison and monotonicity with inverse temperature. Their Lyapunov exponent corresponds to −F here. Lemma 3.3 uses differentiability. For a truncated function with a corner the library uses a separate argument.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

**F. Comets, T. Shiga and N. Yoshida**. Directed polymers in a random environment: path localization and strong disorder. Bernoulli 9(4) · (2.1), Theorem 2.1 and Corollary 2.2, pp. 708–709 · Lemma 3.1 and (3.8)–(3.11), pp. 711–713. Pilot comparison. The lemma treats a finite family of independent identically distributed positive, nonconstant mean-one variables, with a finite third moment and square-integrable log. The proof relates the predictable log decrement to an overlap before the new layer. The countable estimates with possibly different laws, the explicit lower bound and uniform interval comparison require additional arguments. In (2.1) the weights run through the previous time. Theorem 2.1 uses this prediction in (2.2)–(2.3).

- Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · [author manuscript dated 24 July 2002](https://www.math.nagoya-u.ac.jp/~noby/pdf/csy.pdf) · [Passage](https://doi.org/10.3150/bj/1066223275)

## Proof idea

In weak disorder the limit has positive mean. Its conditional expectation given the first layers equals this mean times the current partition function, which gives uniform integrability. In strong disorder convergence to zero precludes uniform integrability because every mean is one. The zero-one law exhausts the two cases.

## Lean implementation

The martingale and phase arguments use the library’s real version and Mathlib convergence theory.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/phases.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.disorderPhases_iff_uniformIntegrable.json)
