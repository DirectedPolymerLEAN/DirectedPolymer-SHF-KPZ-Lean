# Theorem 3.16 · Translation of normalized partition functions

[Numbered index](../numbers.html#n3.16) · [DP, Theorem 3.16]

Reader’s guide · Martingales and disorder phases · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.DisorderPhases
#check DirectedPolymer.normalizedPartitionFunctions_environmentShift
```

[Dependency map](../maps/DirectedPolymer.normalizedPartitionFunctions_environmentShift.html) · [Text](../maps/DirectedPolymer.normalizedPartitionFunctions_environmentShift.md) · [Data](../maps/DirectedPolymer.normalizedPartitionFunctions_environmentShift.json)

## Mathematical statement

**Assumptions**

A shift moves time forward by a nonnegative integer and translates space by a lattice vector. The deterministic identities use fixed fields.

For admissible β the fixed-endpoint and free-endpoint identities under a shift remain valid after normalization. The duration is unchanged.

## Comparison with the literature

**Deduction**

Translation of the paths and invariance of the field law under shifts explain the reduction to a common starting point.

[Compare by topic](../comparisons.html#n3.16)

## Setting and notation

- In the exponential model ν is the one-site law. An admissible β has finite E[exp(βω)]. Write λ(β) = log E[exp(βω)] and Y = exp(βω − λ(β)) for a normalized weight.
- Wₙ is the normalized partition function over n arrivals from the specified start, with free endpoint. Expectations of Wₙ are taken over the field. W∞ denotes its limit when it exists. Lean uses a lower limit.
- Weak disorder means an almost surely positive finite limit from time zero at the indicated site. Strong disorder means the limit is zero almost surely.

## Scope

- Preservation of the joint law uses independence, a common distribution and coordinate measurability.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

Defining module — DirectedPolymer.Frozen.DisorderPhases.NormalizedPartitionFunctionsEnvironmentShift

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.DisorderPhases
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedPartitionFunctions_environmentShift : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun s : ℝ => Real.exp (β * s)) ν)
  (ω : ℕ+ × LatticeSite d → ℝ) (r : ℕ) (z : LatticeSite d)
  (m n : ℕ) (hmn : m ≤ n) (x y : LatticeSite d),
  (normalizedPointToPointPartitionFunction p ν β hExp (environmentShift r z ω) m n hmn x y =
    normalizedPointToPointPartitionFunction p ν β hExp ω (r + m) (r + n)
      (Nat.add_le_add_left hmn r) (z + x) (z + y)) ∧
  (normalizedPointToPlanePartitionFunction p ν β hExp (environmentShift r z ω) m n hmn x =
    normalizedPointToPlanePartitionFunction p ν β hExp ω (r + m) (r + n)
      (Nat.add_le_add_left hmn r) (z + x))
)
```

## Related results

- [Definition 1.57 · Disorder filtration](../results/DirectedPolymer.disorderFiltration.md) · Paths and partition functions
- [Theorem 3.7 · Reduction of both disorder phases to the origin in the product environment](../results/DirectedPolymer.disorderPhases_iff_canonical.md) · Martingales and disorder phases
- [Theorem 3.20 · Invariance of the phase under shifts](../results/DirectedPolymer.disorderPhases_environmentShift.md) · Martingales and disorder phases
- [Theorem 3.15 · Translation of partition functions](../results/DirectedPolymer.partitionFunctions_environmentShift.md) · Martingales and disorder phases
- [Theorem 3.17 · Shift invariance of the disorder law](../results/DirectedPolymer.environmentShift_preserves_iid_law.md) · Martingales and disorder phases

## Cite this result

[DP, Theorem 3.16] · `\cite[Theorem~3.16]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 3.16 in the bibliography](../bibliography.html?q=3.16)

- [Francis Comets, Tokuzo Shiga, Nobuo Yoshida · (1.6)–(1.7) and the following paragraph, p. 707 (CSY03)](../bibliography.html#CSY03-sd)
- [Francis Comets, Nobuo Yoshida · § 2 · (2.3)–(2.4) (CY06)](../bibliography.html#shift)

The phase conventions are classical. Shifting both the field and the start identifies partition functions path by path. Invariance in distribution then uses identical independent coordinates.

**Disorder phases** · Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · Published text · [author manuscript dated 24 July 2002](https://www.math.nagoya-u.ac.jp/~noby/pdf/csy.pdf)

Published version · (1.6)–(1.7) and the following paragraph, p. 707 · author manuscript dated 24 July 2002 · (1.6)–(1.7) and the paragraph following them, p. 3 · The cited discussion is on p. 707 in the journal and p. 3 in the author manuscript.

For the normalized martingale the authors use the time tail to obtain the zero-one law and define the two phases. The shift identities, general increment law and separate limit or integrability statements here need their own arguments.

**Comparison** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

§2, pp. 1750–1751 and Proposition 3.1, p. 1751

Check the simple symmetric reference law and the moment assumptions before transferring a result.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**F. Comets and N. Yoshida**. Directed Polymers in Random Environment are Diffusive at Weak Disorder. Journal, (2.3)–(2.4) and Proposition 3.1, pp. 1751–1752, (3.8), Theorem 3.2 and Lemma 3.3, pp. 1753–1754, and (6.3), p. 1765. Pilot comparison. The two-path calculation in (6.3) counts the times 1 through n. Proposition 3.1 identifies uniform integrability with weak disorder in their model. The comparison is for the simple random walk and an environment with all exponential moments. The library also handles arbitrary step laws and the two-path identity with extended values. Theorem 3.2 gives the phase comparison and monotonicity with inverse temperature. Their Lyapunov exponent corresponds to −F here. Lemma 3.3 uses differentiability. For a truncated function with a corner the library uses a separate argument.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

**F. Comets, T. Shiga and N. Yoshida**. Directed polymers in a random environment: path localization and strong disorder. Bernoulli 9(4) · (2.1), Theorem 2.1 and Corollary 2.2, pp. 708–709 · Lemma 3.1 and (3.8)–(3.11), pp. 711–713. Pilot comparison. The lemma treats a finite family of independent identically distributed positive, nonconstant mean-one variables, with a finite third moment and square-integrable log. The proof relates the predictable log decrement to an overlap before the new layer. The countable estimates with possibly different laws, the explicit lower bound and uniform interval comparison require additional arguments. In (2.1) the weights run through the previous time. Theorem 2.1 uses this prediction in (2.2)–(2.3).

- Francis Comets, Tokuzo Shiga, Nobuo Yoshida · [Directed polymers in a random environment: path localization and strong disorder](https://doi.org/10.3150/bj/1066223275) · [Bernoulli 9(4) (2003), 705–723](https://doi.org/10.3150/bj/1066223275) · [author manuscript dated 24 July 2002](https://www.math.nagoya-u.ac.jp/~noby/pdf/csy.pdf) · [Passage](https://doi.org/10.3150/bj/1066223275)

## Proof idea

Apply the translation identity before normalization. A common time shift preserves the duration, so the same deterministic normalization appears on both sides.

## Lean implementation

The martingale and phase arguments use the library’s real version and Mathlib convergence theory.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set. Earlier application and example checks refer to the 295-entry version.

[Topic index](../topics/phases.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedPartitionFunctions_environmentShift.json)
