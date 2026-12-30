# Theorem 3.19 · Zero-one law for weak disorder

[Numbered index](../numbers.html#n3.19) · [DP, Theorem 3.19]

Reader’s guide · Martingales and disorder phases · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.DisorderPhases
#check DirectedPolymer.disorder_zero_one_law
```

[Dependency map](../maps/DirectedPolymer.disorder_zero_one_law.html) · [Text](../maps/DirectedPolymer.disorder_zero_one_law.md) · [Data](../maps/DirectedPolymer.disorder_zero_one_law.json)

## Mathematical statement

Work from time zero at a fixed site with admissible β and a measurable independent field of common law ν. The event that the limiting normalized partition function is zero has probability zero or one. Exactly one of weak and strong disorder holds.

## Comparison with the literature

**Different setting**

The phase comparison uses a fixed starting site and an admissible parameter for arbitrary lattice increments. The zero-one law identifies the complementary phase.

**Outstanding reference question**

- Compare the martingale dichotomy with the 1989 paper.

[Compare by topic](../comparisons.html#n3.19)

## Setting and notation

- In the exponential model ν is the one-site law. An admissible β has finite E[exp(βω)]. Write λ(β) = log E[exp(βω)] and Y = exp(βω − λ(β)) for a normalized weight.
- Wₙ is the normalized partition function over n arrivals from the specified start, with free endpoint. Expectations of Wₙ are taken over the field. W∞ denotes its limit when it exists. Lean uses a lower limit.
- Weak disorder means an almost surely positive finite limit from time zero at the indicated site. Strong disorder means the limit is zero almost surely.

## Scope

- Uniform integrability concerns the entire family indexed by duration. Almost sure finiteness of the limit alone does not give it.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.DisorderPhases.DisorderZeroOneLaw

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.DisorderPhases
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem disorder_zero_one_law : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hMeas : ∀ j, Measurable (ω j))
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  (P {η : Ω | normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x = 0} = 0 ∨
   P {η : Ω | normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x = 0} = 1) ∧
  (WeakDisorder p ν β hExp P ω x ∨ StrongDisorder p ν β hExp P ω x) ∧
  ¬ (WeakDisorder p ν β hExp P ω x ∧ StrongDisorder p ν β hExp P ω x)
)
```

## Related results

- [Theorem 3.7 · Reduction of both disorder phases to the origin in the product environment](../results/DirectedPolymer.disorderPhases_iff_canonical.md) · Martingales and disorder phases
- [Definition 3.1 · Weak disorder](../results/DirectedPolymer.WeakDisorder.md) · Martingales and disorder phases
- [Definition 3.13 · Strong disorder](../results/DirectedPolymer.StrongDisorder.md) · Martingales and disorder phases
- [Theorem 3.23 · Uniform integrability and preservation of the mean](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_uniformIntegrable_iff.md) · Martingales and disorder phases
- [Theorem 3.18 · Disorder phases from the lower limit of the normalized partition function](../results/DirectedPolymer.disorderPhases_iff_lowerLimit.md) · Martingales and disorder phases
- [Theorem 3.2 · Uniform integrability criterion for weak disorder](../results/DirectedPolymer.disorderPhases_iff_uniformIntegrable.md) · Martingales and disorder phases

## Cite this result

[DP, Theorem 3.19] · `\cite[Theorem~3.19]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 3.19 in the bibliography](../bibliography.html?q=3.19)

- [Erwin Bolthausen · Zero-one law reported by Comets and Yoshida (Bol89)](../bibliography.html#Bol89-r1)
- [Philippe Carmona, Yueyun Hu · p. 433 and Proposition 5.1, (5.1)–(5.3), p. 444 (CH02)](../bibliography.html#CH02-sd)
- [Francis Comets, Tokuzo Shiga, Nobuo Yoshida · (1.6)–(1.7) and the following paragraph, p. 707 (CSY03)](../bibliography.html#CSY03-sd)
- [Francis Comets, Nobuo Yoshida · § 2 · (1.3), (2.1) (CY06)](../bibliography.html#mart)

Comets and Yoshida relate positivity, convergence in mean and uniform integrability. Carmona and Hu give an earlier result for Gaussian disorder. The zero-one argument is needed to identify the complementary phase.

**Comparison** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

§2, pp. 1750–1751 and Proposition 3.1, p. 1751

Check the simple symmetric reference law and the moment assumptions before transferring a result.

**Disorder phases** · Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · Published text · [author manuscript dated 24 July 2002](https://www.math.nagoya-u.ac.jp/~noby/pdf/csy.pdf)

Published version · (1.6)–(1.7) and the following paragraph, p. 707 · author manuscript dated 24 July 2002 · (1.6)–(1.7) and the paragraph following them, p. 3 · The cited discussion is on p. 707 in the journal and p. 3 in the author manuscript.

For the normalized martingale the authors use the time tail to obtain the zero-one law and define the two phases. The shift identities, general increment law and separate limit or integrability statements here need their own arguments.

**Comparison** · Philippe Carmona, Yueyun Hu · [On the partition function of a directed polymer in a Gaussian random environment](https://doi.org/10.1007/s004400200213) · [Probability Theory and Related Fields 124(3) (2002), 431–457](https://doi.org/10.1007/s004400200213) · [Article text](https://link.springer.com/content/pdf/10.1007/s004400200213.pdf)

p. 433 and Proposition 5.1, (5.1)–(5.3), p. 444

The disorder in this comparison is Gaussian.

**Historical lead** · Erwin Bolthausen · [A note on the diffusion of directed polymers in a random environment](https://doi.org/10.1007/bf01218584) · [Communications in Mathematical Physics 123(4) (1989), 529–534](https://doi.org/10.1007/bf01218584) · Indirect reference · original passage unverified

Through Francis Comets, Nobuo Yoshida · p. 1748, text before (1.3), and [5], p. 1769

Comets and Yoshida explicitly credit Bolthausen with the zero-one alternative for the limiting martingale. The library also formulates the two phases at a fixed starting site for general increments.

**Source status** · The earlier results marked indirect are described through the cited accounts.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**F. Comets and N. Yoshida**. Directed Polymers in Random Environment are Diffusive at Weak Disorder. Journal, (2.3)–(2.4) and Proposition 3.1, pp. 1751–1752, (3.8), Theorem 3.2 and Lemma 3.3, pp. 1753–1754, and (6.3), p. 1765. Pilot comparison. The two-path calculation in (6.3) counts the times 1 through n. Proposition 3.1 identifies uniform integrability with weak disorder in their model. The comparison is for the simple random walk and an environment with all exponential moments. The library also handles arbitrary step laws and the two-path identity with extended values. Theorem 3.2 gives the phase comparison and monotonicity with inverse temperature. Their Lyapunov exponent corresponds to −F here. Lemma 3.3 uses differentiability. For a truncated function with a corner the library uses a separate argument.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

**F. Comets, T. Shiga and N. Yoshida**. Directed polymers in a random environment: path localization and strong disorder. Bernoulli 9(4) · (2.1), Theorem 2.1 and Corollary 2.2, pp. 708–709 · Lemma 3.1 and (3.8)–(3.11), pp. 711–713. Pilot comparison. The lemma treats a finite family of independent identically distributed positive, nonconstant mean-one variables, with a finite third moment and square-integrable log. The proof relates the predictable log decrement to an overlap before the new layer. The countable estimates with possibly different laws, the explicit lower bound and uniform interval comparison require additional arguments. In (2.1) the weights run through the previous time. Theorem 2.1 uses this prediction in (2.2)–(2.3).

- Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · [author manuscript dated 24 July 2002](https://www.math.nagoya-u.ac.jp/~noby/pdf/csy.pdf) · [Passage](https://doi.org/10.3150/bj/1066223275)

## Proof idea

After any fixed time choose a reachable site. Vanishing of the limit forces vanishing of the continuation limit there. The two events have the same probability by shift invariance, so they agree up to a null set. Independence of the time layers gives the zero-one law.

## Lean implementation

The martingale and phase arguments use the library’s real version and Mathlib convergence theory.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/phases.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.disorder_zero_one_law.json)
