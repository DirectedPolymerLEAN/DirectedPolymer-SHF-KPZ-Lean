# Theorem 3.24 · Convergence of fractional moments of the normalized partition function

[Numbered index](../numbers.html#n3.24) · [DP, Theorem 3.24]

Reader’s guide · Martingales and disorder phases · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.MartingaleLimits
#check DirectedPolymer.normalizedPointToPlanePartitionFunction_fractional_moments_tendsto
```

[Dependency map](../maps/DirectedPolymer.normalizedPointToPlanePartitionFunction_fractional_moments_tendsto.html) · [Text](../maps/DirectedPolymer.normalizedPointToPlanePartitionFunction_fractional_moments_tendsto.md) · [Data](../maps/DirectedPolymer.normalizedPointToPlanePartitionFunction_fractional_moments_tendsto.json)

## Mathematical statement

**Assumptions**

Start at time zero at a fixed site. Take an admissible β and independent measurable field coordinates with common law ν.

Fix 0 < θ < 1. The real powers Wₙ^θ are uniformly integrable. Their expectations are finite and tend to the finite expectation of W∞^θ.

## Comparison with the literature

**Deduction**

Nonnegative martingale convergence gives the limit. Preserving the mean requires uniform integrability, whereas powers strictly between zero and one admit a separate bound.

[Compare by topic](../comparisons.html#n3.24)

## Setting and notation

- In the exponential model ν is the one-site law. An admissible β has finite E[exp(βω)]. Write λ(β) = log E[exp(βω)] and Y = exp(βω − λ(β)) for a normalized weight.
- Wₙ is the normalized partition function over n arrivals from the specified start, with free endpoint. Expectations of Wₙ are taken over the field. W∞ denotes its limit when it exists. Lean uses a lower limit.
- Weak disorder means an almost surely positive finite limit from time zero at the indicated site. Strong disorder means the limit is zero almost surely.

## Scope

- Under strong disorder, the expectation of the supremum diverges even though every finite-time expectation is one.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.MartingaleLimits.FractionalMoments

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.MartingaleLimits
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedPointToPlanePartitionFunction_fractional_moments_tendsto : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hMeas : ∀ j, Measurable (ω j))
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1),
  UniformIntegrable (fun n : ℕ => fun η : Ω => ((normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x).toReal) ^ θ) 1 P ∧
  (∀ n : ℕ, (∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x) ^ θ ∂P) < ∞) ∧
  (∫⁻ η, (normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x) ^ θ ∂P) < ∞ ∧
  Tendsto (fun n : ℕ => ∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x) ^ θ ∂P) atTop
    (𝓝 (∫⁻ η, (normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x) ^ θ ∂P))
)
```

## Related results

- [Theorem 1.63 · Real-valued martingale version of the normalized partition function](../results/DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction.md) · Paths and partition functions
- [Theorem 3.2 · Uniform integrability criterion for weak disorder](../results/DirectedPolymer.disorderPhases_iff_uniformIntegrable.md) · Martingales and disorder phases
- [Theorem 4.2 · Bounded second moments and convergence in L²](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_bounded_second_moments_iff_tendsto_L2.md) · Second moments and convergence
- [Theorem 3.23 · Uniform integrability and preservation of the mean](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_uniformIntegrable_iff.md) · Martingales and disorder phases
- [Theorem 3.25 · Maximal and fractional moments in strong disorder](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_strong_disorder_consequences.md) · Martingales and disorder phases

## Cite this result

[DP, Theorem 3.24] · `\cite[Theorem~3.24]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 3.24 in the bibliography](../bibliography.html?q=3.24)

- [Francis Comets, Tokuzo Shiga, Nobuo Yoshida · (1.6)–(1.7) and the following paragraph, p. 707 (CSY03)](../bibliography.html#CSY03-sd)
- [Francis Comets, Nobuo Yoshida · Equation (3.1) (CY06)](../bibliography.html#fraction)

These are consequences of nonnegative martingale convergence and the separate disorder dichotomy. Uniform integrability is needed to retain the first moment. Fractional powers can have better integrability than the martingale itself.

**Comparison** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

§2, pp. 1750–1751 and Proposition 3.1, p. 1751

Check the simple symmetric reference law and the moment assumptions before transferring a result.

**Disorder phases** · Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · Published text · [author manuscript dated 24 July 2002](https://www.math.nagoya-u.ac.jp/~noby/pdf/csy.pdf)

Published version · (1.6)–(1.7) and the following paragraph, p. 707 · author manuscript dated 24 July 2002 · (1.6)–(1.7) and the paragraph following them, p. 3 · The cited discussion is on p. 707 in the journal and p. 3 in the author manuscript.

For the normalized martingale the authors use the time tail to obtain the zero-one law and define the two phases. The shift identities, general increment law and separate limit or integrability statements here need their own arguments.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**F. Comets and N. Yoshida**. Directed Polymers in Random Environment are Diffusive at Weak Disorder. Journal, (2.3)–(2.4) and Proposition 3.1, pp. 1751–1752, (3.8), Theorem 3.2 and Lemma 3.3, pp. 1753–1754, and (6.3), p. 1765. Pilot comparison. The two-path calculation in (6.3) counts the times 1 through n. Proposition 3.1 identifies uniform integrability with weak disorder in their model. The comparison is for the simple random walk and an environment with all exponential moments. The library also handles arbitrary step laws and the two-path identity with extended values. Theorem 3.2 gives the phase comparison and monotonicity with inverse temperature. Their Lyapunov exponent corresponds to −F here. Lemma 3.3 uses differentiability. For a truncated function with a corner the library uses a separate argument.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

**F. Comets, T. Shiga and N. Yoshida**. Directed polymers in a random environment: path localization and strong disorder. Bernoulli 9(4) · (2.1), Theorem 2.1 and Corollary 2.2, pp. 708–709 · Lemma 3.1 and (3.8)–(3.11), pp. 711–713. Pilot comparison. The lemma treats a finite family of independent identically distributed positive, nonconstant mean-one variables, with a finite third moment and square-integrable log. The proof relates the predictable log decrement to an overlap before the new layer. The countable estimates with possibly different laws, the explicit lower bound and uniform interval comparison require additional arguments. In (2.1) the weights run through the previous time. Theorem 2.1 uses this prediction in (2.2)–(2.3).

- Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · [author manuscript dated 24 July 2002](https://www.math.nagoya-u.ac.jp/~noby/pdf/csy.pdf) · [Passage](https://doi.org/10.3150/bj/1066223275)

## Proof idea

For any fixed power strictly between zero and one, its ratio to the first power tends to zero at infinity. The common first moment thus controls the tails of the powers uniformly in time. Almost sure convergence now gives convergence of their expectations.

## Lean implementation

The martingale and phase arguments use the library’s real version and Mathlib convergence theory.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/phases.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedPointToPlanePartitionFunction_fractional_moments_tendsto.json)
