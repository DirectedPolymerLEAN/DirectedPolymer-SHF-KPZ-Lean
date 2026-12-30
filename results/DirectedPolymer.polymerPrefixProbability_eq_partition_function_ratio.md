# Theorem 16.12 · Finite-volume initial segment probability as a partition function ratio

[Numbered index](../numbers.html#n16.12) · [DP, Theorem 16.12]

Reader’s guide · Infinite-volume polymer measures · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.polymerPrefixProbability_eq_partition_function_ratio
```

[Dependency map](../maps/DirectedPolymer.polymerPrefixProbability_eq_partition_function_ratio.html) · [Text](../maps/DirectedPolymer.polymerPrefixProbability_eq_partition_function_ratio.md) · [Data](../maps/DirectedPolymer.polymerPrefixProbability_eq_partition_function_ratio.json)

## Mathematical statement

**Assumptions**

Use a fixed real environment with Gibbs weights at an admissible β. The full partition function is finite. Choose m ≤ n ≤ N.

Fix the environment and suppose the full Gibbs partition function is finite. For m ≤ n ≤ N, multiply the reference probability of the specified initial segment by its normalized site weights and the remaining normalized partition function from its endpoint to N. Divide by the full normalized partition function. No weak disorder assumption is needed.

## Comparison with the literature

**Different setting**

The finite and infinite transition formulas of Comets and Yoshida are the comparison. Countably many starting sites and fixed prefixes may be handled on a common event.

[Compare by topic](../comparisons.html#n16.12)

## Setting and notation

- The reference walk has independent increments with common law p on the integer lattice. Each factor is the site weight at the arrival time and position of the step.
- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.

## Scope

- Only the initial segment is specified. The terminal site is free.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.InfiniteVolume.A5

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Donsker
import DirectedPolymer.AlmostSureInvariance
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem polymerPrefixProbability_eq_partition_function_ratio : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  (ξ : ℕ+ × LatticeSite d → ℝ)
  (m n N : ℕ) (hmn : m ≤ n) (hnN : n ≤ N) (x : LatticeSite d)
  (hf : pointToPlanePartitionFunction p (gibbsFactor β ξ) m N (hmn.trans hnN) x ≠ ∞)
  (a : PathIncrements d (n - m)),
  polymerPrefixProbability p (gibbsFactor β ξ) m n N hmn hnN x hf a =
    unnormalizedPolymerWeight p (normalizedGibbsFactor ν β hExp ξ) m n hmn x a *
      normalizedPointToPlanePartitionFunction p ν β hExp ξ n N hnN
        (pathPosition m n x a ⟨n, hmn, le_rfl⟩) /
      normalizedPointToPlanePartitionFunction p ν β hExp ξ m N (hmn.trans hnN) x
)
```

## Related results

- [Theorem 16.11 · Consistency of infinite-volume initial segment probabilities](../results/DirectedPolymer.infiniteVolumePolymerPrefixProbability_consistent.md) · Infinite-volume polymer measures
- [Theorem 16.1 · Existence of the infinite-volume polymer measure](../results/DirectedPolymer.exists_infiniteVolumePolymerMeasure.md) · Infinite-volume polymer measures
- [Theorem 16.2 · Almost sure convergence in total variation on each fixed initial segment](../results/DirectedPolymer.ae_tendsto_polymerPrefixProbability_totalVariation.md) · Infinite-volume polymer measures
- [Theorem 16.3 · Convergence in mean in total variation, uniformly over initial segment lengths](../results/DirectedPolymer.polymerPrefixProbability_totalVariation_uniform.md) · Infinite-volume polymer measures

## Cite this result

[DP, Theorem 16.12] · `\cite[Theorem~16.12]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 16.12 in the bibliography](../bibliography.html?q=16.12)

- [Francis Comets, Nobuo Yoshida · Equation (4.1) (CY06)](../bibliography.html#ratio)

Comets and Yoshida give finite and infinite transition formulas and convergence on fixed initial segments. Here consistency follows by summing over the intervening endpoint. Countably many starts and fixed prefixes can be handled on a common event. Weak disorder permits division by the positive limiting weight.

**Comparison** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

§4, (4.1)–(4.3) and Proposition 4.1, p. 1756, Proposition 4.3 and (4.7), p. 1758

The finite-horizon transition and the infinite-volume transition are given separately. Proposition 4.1 concerns a fixed initial segment in weak disorder.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Comets and Yoshida**. Infinite-volume polymers. Comets and Yoshida, (2.3)–(2.4), p. 1751, (4.1)–(4.3), p. 1756, Proposition 4.3 and (4.7), pp. 1757–1758. Comparison from the recorded source review. The paper treats simple symmetric walk with stronger moment hypotheses. The uniform prefix estimate and the results on late meetings involve further arguments.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

## Proof idea

Keep the initial increments fixed and sum the remaining path weights starting at their endpoint. The initial factors come out of this sum. Divide by the full partition function. The argument takes place in a fixed environment at finite duration.

## Lean implementation

The construction adapts Etienne Marion’s Mathlib measurability argument for trajectory laws. The library supplies the countable path, renewal and overlap steps.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/infinite.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.polymerPrefixProbability_eq_partition_function_ratio.json)
