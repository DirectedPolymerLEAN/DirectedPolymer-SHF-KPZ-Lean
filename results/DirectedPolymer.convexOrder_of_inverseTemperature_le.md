# Theorem 11.2 · Convex order of normalized partition functions as inverse temperature varies

[Numbered index](../numbers.html#n11.2) · [DP, Theorem 11.2]

Reader’s guide · Convex order and disorder phases · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.PolymerComparisons.B2
#check DirectedPolymer.convexOrder_of_inverseTemperature_le
```

[Dependency map](../maps/DirectedPolymer.convexOrder_of_inverseTemperature_le.html) · [Text](../maps/DirectedPolymer.convexOrder_of_inverseTemperature_le.md) · [Data](../maps/DirectedPolymer.convexOrder_of_inverseTemperature_le.json)

## Mathematical statement

**Assumptions**

Compare two nonnegative inverse temperatures in increasing order. Fix both the step law and the disorder law. Finiteness of the exponential moment at the larger inverse temperature implies finiteness at the smaller one.

Increasing the nonnegative inverse temperature between two admissible values for a fixed model increases the law of the normalized partition function in convex order, at every duration.

## Comparison with the literature

**Different setting**

The comparison allows arbitrary increments and uses the exponential moment at the larger inverse temperature. The source note distinguishes the derivative from the printed display.

**Outstanding reference question**

- The published display (5.9) still differs from the preceding derivative. The comparison uses that derivative. Check for a correction when the source is updated.

[Compare by topic](../comparisons.html#n11.2)

## Setting and notation

- The inverse temperature varies. The two partition function laws being compared are defined on their respective canonical product environments.

## Scope

- The comparisons are between distributions at a common fixed duration and do not require a coupling of the two environments.
- Compare Lacoin, Lemma 5.2, with the normalized site laws used here.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.PolymerComparisons.B2

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.PolymerComparisons.B2
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem convexOrder_of_inverseTemperature_le : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β₁ β₂ : ℝ) (h₁ : 0 ≤ β₁) (h₁₂ : β₁ ≤ β₂)
  (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν) (N : ℕ),
  let hExp₁ := integrable_exp_mul_of_nonneg_of_le (X := id) hExp₂ h₁ h₁₂
  ConvexOrder (normalizedPointToPlanePartitionFunctionLaw p ν β₁ hExp₁ N)
    (normalizedPointToPlanePartitionFunctionLaw p ν β₂ hExp₂ N)
)
```

## Related results

- [Theorem 11.12 · Convex order from normalized site weights to normalized partition functions](../results/DirectedPolymer.convexOrder_of_normalizedDisorderWeight.md) · Convex order and disorder phases
- [Theorem 11.13 · Convex order of normalized partition functions under convolution of step laws](../results/DirectedPolymer.convexOrder_of_convolution.md) · Convex order and disorder phases
- [Theorem 11.3 · Transfer of disorder phases by convex order](../results/DirectedPolymer.disorderPhases_of_convexOrder.md) · Convex order and disorder phases
- [Theorem 11.15 · Comparison of normalized free energies by convex order](../results/DirectedPolymer.normalizedFreeEnergy_le_of_convexOrder.md) · Convex order and disorder phases
- [Theorem 11.18 · Comparison of integrability exponents by convex order](../results/DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_convexOrder.md) · Convex order and disorder phases
- [Theorem 11.11 · Independence of the partition function law from the starting point](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw_eq_map_and_mean.md) · Convex order and disorder phases
- [Theorem 11.1 · Convex order by excess above a threshold](../results/DirectedPolymer.convexOrder_iff_integral_posPart_le.md) · Convex order and disorder phases
- [Definition 11.10 · Law of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw.md) · Convex order and disorder phases

## Cite this result

[DP, Theorem 11.2] · `\cite[Theorem~11.2]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 11.2 in the bibliography](../bibliography.html?q=11.2)

- [Francis Comets, Nobuo Yoshida · Lemma 3.3(b) (CY06)](../bibliography.html#lem-3-3)
- [Hubert Lacoin · Lemmas 5.1–5.2 (Lac26)](../bibliography.html#Lac26-r2)

Comets and Yoshida prove monotonicity for smooth concave functions with a growth bound. Lacoin states the convex order comparison for simple random walk. Here the step distribution is arbitrary and only the exponential moment at the larger inverse temperature is required.

**Comparison** · Hubert Lacoin · [The localization transition for the directed polymer in a random environment is smooth](https://doi.org/10.5802/pmihes.28) · [Publications Mathématiques de l’IHÉS, online first (2026), 1–27](https://doi.org/10.5802/pmihes.28) · [Article text](https://pmihes.centre-mersenne.org/item/10.5802/pmihes.28.pdf#page=17) · [arXiv 2505.13382v2](https://arxiv.org/pdf/2505.13382v2)

Published version · §5.2, (5.7)–(5.8), p. 15, and Lemmas 5.1–5.2, p. 16 · arXiv 2505.13382v2 · §5.2, (30)–(31) and Lemmas 5.1–5.2, pp. 16–17 · The equations were renumbered. The lemma numbers agree.

Lacoin credits Comets and Yoshida for the earlier comparison. In (5.9) the disorder variable has an extra factor of β. The derivative immediately above the display gives the correct centered factor. The library compares truncated expectations directly.

**Earlier comparison** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

Lemma 3.3, p. 1754 and proof of Theorem 3.2, p. 1755

Lemma 3.3(b) makes the expectation of a smooth concave function nonincreasing for nonnegative inverse temperature. The derivative of the function has a polynomial bound at zero and infinity. Negating the function reverses the comparison.

**Source status** · For the convex order comparison use the derivative just above (5.9).

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Lacoin · Junk (2020, 2022)**. Convex order and comparison of polymer laws. Lacoin, §5.2, (5.7)–(5.8), p. 15, and Lemmas 5.1–5.2, p. 16 · Junk (2020), Theorem 1 and Corollary 1, p. 99, and Corollary 2, p. 101 · Junk (2022), Theorem 1.1(i), p. 1089, and (8), p. 1091. Comparison from the recorded source review. Lacoin compares site weights. Junk compares walks by adding an independent walk. These are different ways to order partition functions. The criterion for an all-time maximum has separate hypotheses.

- Hubert Lacoin · [The localization transition for the directed polymer in a random environment is smooth](https://doi.org/10.5802/pmihes.28) · [Publications Mathématiques de l’IHÉS, online first (2026), 1–27](https://doi.org/10.5802/pmihes.28) · [arXiv 2505.13382v2](https://arxiv.org/pdf/2505.13382v2) · [Article text](https://pmihes.centre-mersenne.org/item/10.5802/pmihes.28.pdf) · [Passage](https://pmihes.centre-mersenne.org/item/10.5802/pmihes.28.pdf#page=16)

- Stefan Junk · [Comparison of partition functions in a space–time random environment](https://doi.org/10.1007/s10955-020-02566-4) · [Journal of Statistical Physics 181(1) (2020), 95–115](https://doi.org/10.1007/s10955-020-02566-4) · [arXiv 1811.03684v1](https://arxiv.org/pdf/1811.03684v1) · [Passage](https://doi.org/10.1007/s10955-020-02566-4)

- Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1) · [Passage](https://doi.org/10.1007/s00220-021-04259-9)

## Proof idea

Both normalized partition functions have mean one. At any positive cutoff, the mean of the partition function truncated at that cutoff is no larger at the higher inverse temperature. The characterization of convex order by truncated means gives the stated ordering at each duration.

## Lean implementation

The implementation combines Mathlib convexity with local partition function and conditional expectation arguments.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/comparisons.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.convexOrder_of_inverseTemperature_le.json)
