# Definition 16.5 · Infinite-volume initial segment probabilities

[Numbered index](../numbers.html#n16.5) · [DP, Definition 16.5]

Reader’s guide · Infinite-volume polymer measures · definition · Source checks of 25 December 2026

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.infiniteVolumePolymerPrefixProbability
```

[Dependency map](../maps/DirectedPolymer.infiniteVolumePolymerPrefixProbability.html) · [Text](../maps/DirectedPolymer.infiniteVolumePolymerPrefixProbability.md) · [Data](../maps/DirectedPolymer.infiniteVolumePolymerPrefixProbability.json)

## Mathematical statement

**Assumptions**

Fix the walk and disorder law at admissible β. For the probabilistic interpretation of the ratios use weak disorder.

For a specified sequence of n − m increments from (m,x) ending at y, multiply its reference probability by the normalized weights collected along it and by W_(n,∞)(y), then divide by W_(m,∞)(x). Under weak disorder this is almost surely the probability of that initial segment.

## Setting and notation

- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- The numerator uses the limit from the last point of the initial segment. The starting site carries no weight at the starting time.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerPrefixProbability

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.InfiniteVolume.C1
import DirectedPolymer.Frozen.InfiniteVolume.C2
import DirectedPolymer.Frozen.InfiniteVolume.C3
import DirectedPolymer.Frozen.InfiniteVolume.C4
import DirectedPolymer.Frozen.InfiniteVolume.C5
import DirectedPolymer.Frozen.InfiniteVolume.B1
import DirectedPolymer.Donsker
import DirectedPolymer.AlmostSureInvariance
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
noncomputable def infiniteVolumePolymerPrefixProbability {d : ℕ+} (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ)
    (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
    (a : PathIncrements d (n - m)) : ℝ≥0∞ :=
  unnormalizedPolymerWeight p (normalizedGibbsFactor ν β hExp ω) m n hmn x a *
    normalizedPointToPlanePartitionFunctionLowerLimitFrom p ν β hExp ω n
      (pathPosition m n x a ⟨n, hmn, le_rfl⟩) /
    normalizedPointToPlanePartitionFunctionLowerLimitFrom p ν β hExp ω m x
```

## Related results

- [Definition 16.4 · Lower limit of the normalized partition function from a general start](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom.md) · Infinite-volume polymer measures
- [Definition 16.6 · Infinite-volume transition probabilities](../results/DirectedPolymer.infiniteVolumePolymerTransitionProbability.md) · Infinite-volume polymer measures
- [Theorem 16.1 · Existence of the infinite-volume polymer measure](../results/DirectedPolymer.exists_infiniteVolumePolymerMeasure.md) · Infinite-volume polymer measures
- [Theorem 16.2 · Almost sure convergence in total variation on each fixed initial segment](../results/DirectedPolymer.ae_tendsto_polymerPrefixProbability_totalVariation.md) · Infinite-volume polymer measures
- [Theorem 16.3 · Convergence in mean in total variation, uniformly over initial segment lengths](../results/DirectedPolymer.polymerPrefixProbability_totalVariation_uniform.md) · Infinite-volume polymer measures

## Cite this result

[DP, Definition 16.5] · `\cite[Definition~16.5]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Definition 16.5 in the bibliography](../bibliography.html?q=16.5)

- [Francis Comets, Nobuo Yoshida · § 4 · (4.1)–(4.2) (CY06)](../bibliography.html#d-kernels)

Comets and Yoshida construct the infinite-volume law in weak disorder. The library separates identities for probabilities of initial segments from existence and convergence of the law. In the almost sure assertion the initial segment has fixed length.

**Convention** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

§4, (4.1)–(4.3) and Proposition 4.1, p. 1756, Proposition 4.3 and (4.7), p. 1758

Proposition 4.3 already takes the supremum over initial segment lengths after averaging over disorder. The proof first controls the weighted variation.

## Other comparisons for the topic

Definition and convention. Compare the settings before attributing a full Lean statement to a cited work.

**Comets and Yoshida**. Infinite-volume polymers. Comets and Yoshida, (2.3)–(2.4), p. 1751, (4.1)–(4.3), p. 1756, Proposition 4.3 and (4.7), pp. 1757–1758. Comparison from the recorded source review. The paper treats simple symmetric walk with stronger moment hypotheses. The uniform prefix estimate and the results on late meetings involve further arguments.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

## Lean implementation

The construction adapts Etienne Marion’s Mathlib measurability argument for trajectory laws. The library supplies the countable path, renewal and overlap steps.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/infinite.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.infiniteVolumePolymerPrefixProbability.json)
