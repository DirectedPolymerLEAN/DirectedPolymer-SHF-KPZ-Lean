# Theorem 1.61 · Mean normalized point-to-point partition function

[Numbered index](../numbers.html#n1.61) · [DP, Theorem 1.61]

Reader’s guide · Paths and partition functions · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.RandomEnvironment
#check DirectedPolymer.normalizedPointToPointPartitionFunction_first_moment
```

[Dependency map](../maps/DirectedPolymer.normalizedPointToPointPartitionFunction_first_moment.html) · [Text](../maps/DirectedPolymer.normalizedPointToPointPartitionFunction_first_moment.md) · [Data](../maps/DirectedPolymer.normalizedPointToPointPartitionFunction_first_moment.json)

## Mathematical statement

**Assumptions**

Use the independent field with common law ν, admissible β and measurable coordinates. Time is discrete.

For measurable disorder coordinates, the normalized partition function with a prescribed endpoint is measurable and almost surely finite. Its expectation is the reference transition probability.

## Comparison with the literature

**Deduction**

The identities use the normalization at one site and independence between time layers. Fixing the endpoint retains its reference walk probability.

[Compare by topic](../comparisons.html#n1.61)

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Two copies used for meeting probabilities start together.
- For times m ≤ n, a path starting at x at time m collects the weights of its arrivals at times m + 1 through n. A free endpoint means summing over all terminal sites.
- In the exponential model ν is the one-site law. An admissible β has finite E[exp(βω)]. Write λ(β) = log E[exp(βω)] and Y = exp(βω − λ(β)) for a normalized weight.

## Scope

- The extended nonnegative partition function and its real-valued martingale version are distinguished explicitly.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.NormalizationAndMartingale.NormalizedPointToPointFirstMoment

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.RandomEnvironment
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedPointToPointPartitionFunction_first_moment : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hMeas : ∀ j, Measurable (ω j))
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x y : LatticeSite d),
  Measurable (fun η =>
    normalizedPointToPointPartitionFunction p ν β hExp (fun j => ω j η) m n hmn x y) ∧
  (∫⁻ η, normalizedPointToPointPartitionFunction p ν β hExp
    (fun j => ω j η) m n hmn x y ∂P) = referenceWalkTransitionProbability p m n hmn x y ∧
  ∀ᵐ η ∂P, normalizedPointToPointPartitionFunction p ν β hExp
    (fun j => ω j η) m n hmn x y ≠ ∞
)
```

## Related results

- [Definition 1.57 · Disorder filtration](../results/DirectedPolymer.disorderFiltration.md) · Paths and partition functions
- [Theorem 3.22 · Almost sure convergence of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit.md) · Martingales and disorder phases
- [Theorem 3.23 · Uniform integrability and preservation of the mean](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_uniformIntegrable_iff.md) · Martingales and disorder phases
- [Theorem 1.60 · Mean normalized point-to-plane partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md) · Paths and partition functions
- [Theorem 1.62 · Martingale property of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property.md) · Paths and partition functions

## Cite this result

[DP, Theorem 1.61] · `\cite[Theorem~1.61]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 1.61 in the bibliography](../bibliography.html?q=1.61)

- [Francis Comets, Tokuzo Shiga, Nobuo Yoshida · §1, pp. 705–707, (1.1)–(1.6) (CSY03)](../bibliography.html#CSY03-sc)
- [Francis Comets, Nobuo Yoshida · §§ 1–2 (CY06)](../bibliography.html#r-model)

Compare the normalized polymer martingale of Comets, Shiga and Yoshida. The identities use independence of distinct time layers. A prescribed endpoint retains its reference transition probability after averaging.

**Model and martingale** · Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · Published text · [author manuscript dated 24 July 2002](https://www.math.nagoya-u.ac.jp/~noby/pdf/csy.pdf)

Published version · §1, pp. 705–707, (1.1)–(1.6) · author manuscript dated 24 July 2002 · (1.1)–(1.6), pp. 2–3 · The journal preserves the convention in the author manuscript. The starting position carries no weight.

The authors weight arrivals of a simple symmetric walk in nonconstant disorder with all exponential moments. Their partition function already includes the normalization. Fixed endpoints and arbitrary increments require the corresponding reference probabilities.

**Comparison** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

§2, pp. 1750–1751, (3.8) and Theorem 3.2, pp. 1753–1754

Check the simple symmetric reference law and the moment assumptions before transferring a result.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**F. Comets and N. Yoshida**. Directed Polymers in Random Environment are Diffusive at Weak Disorder. Journal, (2.3)–(2.4) and Proposition 3.1, pp. 1751–1752, (3.8), Theorem 3.2 and Lemma 3.3, pp. 1753–1754, and (6.3), p. 1765. Pilot comparison. The two-path calculation in (6.3) counts the times 1 through n. Proposition 3.1 identifies uniform integrability with weak disorder in their model. The comparison is for the simple random walk and an environment with all exponential moments. The library also handles arbitrary step laws and the two-path identity with extended values. Theorem 3.2 gives the phase comparison and monotonicity with inverse temperature. Their Lyapunov exponent corresponds to −F here. Lemma 3.3 uses differentiability. For a truncated function with a corner the library uses a separate argument.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

**F. Comets, T. Shiga and N. Yoshida**. Directed polymers in a random environment: path localization and strong disorder. Bernoulli 9(4) · (2.1), Theorem 2.1 and Corollary 2.2, pp. 708–709 · Lemma 3.1 and (3.8)–(3.11), pp. 711–713. Pilot comparison. The lemma treats a finite family of independent identically distributed positive, nonconstant mean-one variables, with a finite third moment and square-integrable log. The proof relates the predictable log decrement to an overlap before the new layer. The countable estimates with possibly different laws, the explicit lower bound and uniform interval comparison require additional arguments. In (2.1) the weights run through the previous time. Theorem 2.1 uses this prediction in (2.2)–(2.3).

- Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · [author manuscript dated 24 July 2002](https://www.math.nagoya-u.ac.jp/~noby/pdf/csy.pdf) · [Passage](https://doi.org/10.3150/bj/1066223275)

## Proof idea

Sum only over paths reaching the specified endpoint. Integrating the independent normalized weights along each such path leaves its reference probability. These probabilities sum to the reference transition probability.

## Lean implementation

The library implements the normalization and constructs a real martingale using Mathlib.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/paths.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedPointToPointPartitionFunction_first_moment.json)
