# Definition 11.4 · Convex order of probability measures

[Numbered index](../numbers.html#n11.4) · [DP, Definition 11.4]

Reader’s guide · Convex order and disorder phases · definition · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.PolymerComparisons.A3
#check DirectedPolymer.ConvexOrder
```

[Dependency map](../maps/DirectedPolymer.ConvexOrder.html) · [Text](../maps/DirectedPolymer.ConvexOrder.md) · [Data](../maps/DirectedPolymer.ConvexOrder.json)

## Mathematical statement

**Assumptions**

Both measures must be probability laws with finite first moments. These requirements are included in the definition.

Two integrable probability laws are ordered in convex order if every convex real function integrable under both has smaller or equal expectation under the first law.

## Setting and notation

- A smaller law in convex order has smaller or equal expectation for every admissible convex function. The two means agree.

## Scope

- Weak inequalities in convex order allow equality in distribution.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.PolymerComparisons.ConvexOrder

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.PolymerComparisons.A3
import DirectedPolymer.Frozen.PolymerComparisons.A1
import DirectedPolymer.Frozen.PolymerComparisons.A2
import DirectedPolymer.Frozen.PolymerComparisons.A4
import DirectedPolymer.Frozen.PolymerComparisons.A5
import DirectedPolymer.Frozen.PolymerComparisons.A6
import DirectedPolymer.Frozen.StoppedMoments.B3
import DirectedPolymer.Frozen.FirstCrossings.A1
import DirectedPolymer.Frozen.FirstCrossings.A2
import DirectedPolymer.Frozen.FirstCrossings.A3
import DirectedPolymer.Frozen.NegativeMoments.B3
import DirectedPolymer.Frozen.NegativeMoments.B4
import DirectedPolymer.Frozen.PolymerComparisons.B1
import DirectedPolymer.Frozen.PolymerComparisons.B2
import DirectedPolymer.Frozen.PolymerComparisons.B5
import DirectedPolymer.Frozen.PolymerComparisons.B4
import DirectedPolymer.Frozen.PolymerComparisons.B6
import DirectedPolymer.Frozen.PolymerComparisons.C6
import DirectedPolymer.Frozen.PolymerComparisons.B3
import DirectedPolymer.Frozen.PolymerComparisons.C7
import DirectedPolymer.Frozen.NegativeMoments.A3
import DirectedPolymer.Frozen.StoppedMoments.C3
import DirectedPolymer.Frozen.NegativeMomentsAndCollisions.A4
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
def ConvexOrder (μ ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
  Integrable (id : ℝ → ℝ) μ ∧ Integrable (id : ℝ → ℝ) ν ∧
  ∀ f : ℝ → ℝ, ConvexOn ℝ Set.univ f → Integrable f μ → Integrable f ν →
    (∫ r, f r ∂μ) ≤ ∫ r, f r ∂ν
```

## Related results

- [Theorem 11.1 · Convex order by excess above a threshold](../results/DirectedPolymer.convexOrder_iff_integral_posPart_le.md) · Convex order and disorder phases
- [Theorem 11.2 · Convex order of normalized partition functions as inverse temperature varies](../results/DirectedPolymer.convexOrder_of_inverseTemperature_le.md) · Convex order and disorder phases
- [Theorem 11.3 · Transfer of disorder phases by convex order](../results/DirectedPolymer.disorderPhases_of_convexOrder.md) · Convex order and disorder phases

## Cite this result

[DP, Definition 11.4] · `\cite[Definition~11.4]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Definition 11.4 in the bibliography](../bibliography.html?q=11.4)

- [Hubert Lacoin · Section 5.2, equations (5.7)–(5.8) (Lac26)](../bibliography.html#Lac26-r1)
- [Moshe Shaked, J. George Shanthikumar · Section 3.A.1, equations (3.A.1)–(3.A.2) (SS07)](../bibliography.html#SS07-r1)

The library requires finite first moments and compares convex functions that are integrable under both laws. The two affine functions x and −x force the means to agree.

**Definition of convex order** · Moshe Shaked, J. George Shanthikumar · [Stochastic Orders](https://doi.org/10.1007/978-0-387-34675-5) · [Springer Series in Statistics, Springer (2007)](https://doi.org/10.1007/978-0-387-34675-5) · Book · [Chapter 3](https://doi.org/10.1007/978-0-387-34675-5_3)

§3.A.1, (3.A.1)–(3.A.2), pp. 109–110

The book defines the order by expectations of convex functions and records equality of means. The comparison with Lacoin below explains the equivalent convention using nonnegative convex functions.

**Application to polymer weights** · Hubert Lacoin · [The localization transition for the directed polymer in a random environment is smooth](https://doi.org/10.5802/pmihes.28) · [Publications Mathématiques de l’IHÉS, online first (2026), 1–27](https://doi.org/10.5802/pmihes.28) · [Article text](https://pmihes.centre-mersenne.org/item/10.5802/pmihes.28.pdf#page=16) · [arXiv 2505.13382v2](https://arxiv.org/pdf/2505.13382v2)

Published version · §5.2, (5.7)–(5.8), p. 15, and [39], p. 27 · arXiv 2505.13382v2 · §5.2, (30)–(31) and Lemmas 5.1–5.2, pp. 16–17 · The two equations were renumbered. The lemmas illustrate the use of this order for polymers.

Lacoin assumes equal means and compares nonnegative convex functions. Subtract a supporting affine function from an integrable convex function to make it nonnegative. Conversely, approximate a nonnegative convex function from below by successive maxima of zero and supporting lines at a dense sequence of points. Each maximum is integrable for both laws. Monotone convergence gives the comparison even for infinite expectations.

## Other comparisons for the topic

Definition and convention. Compare the settings before attributing a full Lean statement to a cited work.

**Lacoin · Junk (2020, 2022)**. Convex order and comparison of polymer laws. Lacoin, §5.2, (5.7)–(5.8), p. 15, and Lemmas 5.1–5.2, p. 16 · Junk (2020), Theorem 1 and Corollary 1, p. 99, and Corollary 2, p. 101 · Junk (2022), Theorem 1.1(i), p. 1089, and (8), p. 1091. Comparison from the recorded source review. Lacoin compares site weights. Junk compares walks by adding an independent walk. These are different ways to order partition functions. The criterion for an all-time maximum has separate hypotheses.

- Hubert Lacoin · [The localization transition for the directed polymer in a random environment is smooth](https://doi.org/10.5802/pmihes.28) · [Publications Mathématiques de l’IHÉS, online first (2026), 1–27](https://doi.org/10.5802/pmihes.28) · [arXiv 2505.13382v2](https://arxiv.org/pdf/2505.13382v2) · [Article text](https://pmihes.centre-mersenne.org/item/10.5802/pmihes.28.pdf) · [Passage](https://pmihes.centre-mersenne.org/item/10.5802/pmihes.28.pdf#page=16)

- Stefan Junk · [Comparison of partition functions in a space–time random environment](https://doi.org/10.1007/s10955-020-02566-4) · [Journal of Statistical Physics 181(1) (2020), 95–115](https://doi.org/10.1007/s10955-020-02566-4) · [arXiv 1811.03684v1](https://arxiv.org/pdf/1811.03684v1) · [Passage](https://doi.org/10.1007/s10955-020-02566-4)

- Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1) · [Passage](https://doi.org/10.1007/s00220-021-04259-9)

## Lean implementation

This definition expresses convex order by comparing expectations. The proof of the equivalent criterion in Theorem 11.1 adapts work by The Formal Papers Authors in Google DeepMind’s formal-papers library.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/comparisons.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.ConvexOrder.json)
