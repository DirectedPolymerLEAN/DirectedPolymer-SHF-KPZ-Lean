# Theorem 16.9 · One-step transitions in infinite volume

[Numbered index](../numbers.html#n16.9) · [DP, Theorem 16.9]

Reader’s guide · Infinite-volume polymer measures · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.infiniteVolumePolymerTransitionProbability_one_step_and_sum
```

[Dependency map](../maps/DirectedPolymer.infiniteVolumePolymerTransitionProbability_one_step_and_sum.html) · [Text](../maps/DirectedPolymer.infiniteVolumePolymerTransitionProbability_one_step_and_sum.md) · [Data](../maps/DirectedPolymer.infiniteVolumePolymerTransitionProbability_one_step_and_sum.json)

## Mathematical statement

**Assumptions**

Assume weak disorder at the given site and admissible β in an independent, identically distributed environment.

Assume weak disorder at one site. Almost surely all starting limits are positive and finite, every transition row sums to one and the zero-duration transition stays at the start. In one step multiply the reference probability by the normalized weight at arrival and the ratio of the arrival limit to the starting limit.

## Comparison with the literature

**Different setting**

The finite and infinite transition formulas of Comets and Yoshida are the comparison. Countably many starting sites and fixed prefixes may be handled on a common event.

[Compare by topic](../comparisons.html#n16.9)

## Setting and notation

- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- For the infinite-volume polymer use weak disorder. The decomposition of the limiting partition function itself precedes division by a positive limit.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.InfiniteVolume.A2

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Donsker
import DirectedPolymer.AlmostSureInvariance
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem infiniteVolumePolymerTransitionProbability_one_step_and_sum : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x),
  ∀ᵐ η ∂P,
    let ξ := fun j => ω j η
    let W := normalizedPointToPlanePartitionFunctionLowerLimitFrom p ν β hExp ξ
    let transition := infiniteVolumePolymerTransitionProbability p ν β hExp ξ
    ∀ (m : ℕ) (y : LatticeSite d),
      0 < W m y ∧ W m y < ∞ ∧
      (∀ (n : ℕ) (hmn : m ≤ n), (∑' z, transition m n hmn y z) = 1) ∧
      (∀ z, transition m m le_rfl y z = if z = y then 1 else 0) ∧
      (∀ z, transition m (m+1) (Nat.le_succ m) y z =
        p (z - y) *
        ENNReal.ofReal (normalizedGibbsFactor ν β hExp ξ (⟨m+1, Nat.succ_pos m⟩, z)).val *
        W (m+1) z / W m y)
)
```

## Related results

- [Theorem 16.8 · Decomposition of the limiting partition function at an intermediate time](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom_restart.md) · Infinite-volume polymer measures
- [Theorem 16.10 · Composition of infinite-volume transitions](../results/DirectedPolymer.infiniteVolumePolymerTransitionProbability_chapmanKolmogorov.md) · Infinite-volume polymer measures
- [Theorem 16.1 · Existence of the infinite-volume polymer measure](../results/DirectedPolymer.exists_infiniteVolumePolymerMeasure.md) · Infinite-volume polymer measures
- [Theorem 16.2 · Almost sure convergence in total variation on each fixed initial segment](../results/DirectedPolymer.ae_tendsto_polymerPrefixProbability_totalVariation.md) · Infinite-volume polymer measures
- [Theorem 16.3 · Convergence in mean in total variation, uniformly over initial segment lengths](../results/DirectedPolymer.polymerPrefixProbability_totalVariation_uniform.md) · Infinite-volume polymer measures

## Cite this result

[DP, Theorem 16.9] · `\cite[Theorem~16.9]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 16.9 in the bibliography](../bibliography.html?q=16.9)

- [Francis Comets, Nobuo Yoshida · Equation (4.2) (CY06)](../bibliography.html#kernel)

Comets and Yoshida give finite and infinite transition formulas and convergence on fixed initial segments. Here consistency follows by summing over the intervening endpoint. Countably many starts and fixed prefixes can be handled on a common event. Weak disorder permits division by the positive limiting weight.

**Comparison** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

§4, (4.1)–(4.3) and Proposition 4.1, p. 1756, Proposition 4.3 and (4.7), p. 1758

The finite-horizon transition and the infinite-volume transition are given separately. Proposition 4.1 concerns a fixed initial segment in weak disorder.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Comets and Yoshida**. Infinite-volume polymers. Comets and Yoshida, (2.3)–(2.4), p. 1751, (4.1)–(4.3), p. 1756, Proposition 4.3 and (4.7), pp. 1757–1758. Comparison from the recorded source review. The paper treats simple symmetric walk with stronger moment hypotheses. The uniform prefix estimate and the results on late meetings involve further arguments.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

## Proof idea

Shift weak disorder to each starting time and site and intersect the countably many events of probability one. The decomposition of the limiting partition function now gives a row sum of one after division by the starting limit. Evaluate the empty path and the single step separately.

## Lean implementation

The construction adapts Etienne Marion’s Mathlib measurability argument for trajectory laws. The library supplies the countable path, renewal and overlap steps.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/infinite.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.infiniteVolumePolymerTransitionProbability_one_step_and_sum.json)
