# Theorem 16.13 · Almost sure convergence of visit probabilities at a fixed time

[Numbered index](../numbers.html#n16.13) · [DP, Theorem 16.13]

Reader’s guide · Infinite-volume polymer measures · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.ae_tendsto_polymerVisitProbability_totalVariation
```

[Dependency map](../maps/DirectedPolymer.ae_tendsto_polymerVisitProbability_totalVariation.html) · [Text](../maps/DirectedPolymer.ae_tendsto_polymerVisitProbability_totalVariation.md) · [Data](../maps/DirectedPolymer.ae_tendsto_polymerVisitProbability_totalVariation.json)

## Mathematical statement

**Assumptions**

Assume weak disorder at the given site and admissible β in an independent, identically distributed environment.

Assume weak disorder at x and start at (0,x). Almost surely, for each fixed positive time k, the sum over all sites of the absolute differences between the finite and infinite volume visit probabilities at k tends to zero as N tends to infinity.

## Comparison with the literature

**Deduction**

Project the initial segment law onto its endpoint. This cannot increase the total variation distance.

[Compare by topic](../comparisons.html#n16.13)

## Setting and notation

- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.
- A visit probability concerns a fixed site at a fixed positive time under the polymer law of the stated horizon.

## Scope

- For the infinite-volume polymer use weak disorder. The decomposition of the limiting partition function itself precedes division by a positive limit.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.InfiniteVolume.A9

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Donsker
import DirectedPolymer.AlmostSureInvariance
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem ae_tendsto_polymerVisitProbability_totalVariation : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x),
  let ξ := fun η j => ω j η
  let v := fun (N k : ℕ+) (η : Ω) (y : LatticeSite d) =>
    if hk : k.val ≤ N.val then
      if hf : pointToPlanePartitionFunction p (gibbsFactor β (ξ η)) 0 N (Nat.zero_le _) x ≠ ∞ then
        polymerVisitProbability p (gibbsFactor β (ξ η)) 0 N (Nat.zero_le _) x hf
          ⟨k.val, Nat.zero_le _, hk⟩ y
      else 0
    else 0
  let vLimit := fun (k : ℕ+) (η : Ω) (y : LatticeSite d) =>
    (infiniteVolumePolymerTransitionProbability p ν β hExp (ξ η) 0 k (Nat.zero_le _) x y).toReal
  ∀ᵐ η ∂P, ∀ k, Tendsto
    (fun N => ∑' y, ENNReal.ofReal |v N k η y - vLimit k η y|) atTop (𝓝 0)
)
```

## Related results

- [Theorem 16.3 · Convergence in mean in total variation, uniformly over initial segment lengths](../results/DirectedPolymer.polymerPrefixProbability_totalVariation_uniform.md) · Infinite-volume polymer measures
- [Theorem 14.1 · Delocalization in weak disorder via the expected supremum of visit probabilities](../results/DirectedPolymer.tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder.md) · Delocalization and removal of a layer
- [Definition 5.11 · Polymer visit probability](../results/DirectedPolymer.polymerVisitProbability.md) · Free energy and critical points
- [Theorem 16.1 · Existence of the infinite-volume polymer measure](../results/DirectedPolymer.exists_infiniteVolumePolymerMeasure.md) · Infinite-volume polymer measures
- [Theorem 16.2 · Almost sure convergence in total variation on each fixed initial segment](../results/DirectedPolymer.ae_tendsto_polymerPrefixProbability_totalVariation.md) · Infinite-volume polymer measures

## Cite this result

[DP, Theorem 16.13] · `\cite[Theorem~16.13]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 16.13 in the bibliography](../bibliography.html?q=16.13)

- [Francis Comets, Nobuo Yoshida · § 4 · (4.1)–(4.3) (CY06)](../bibliography.html#r-prefix)

Pass from the finite prefix law to its endpoint marginal at the fixed observation time. Taking a marginal cannot increase the total variation distance.

**Comparison** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

§4, (4.1)–(4.3) and Proposition 4.1, p. 1756, Proposition 4.3 and (4.7), p. 1758

Proposition 4.3 already takes the supremum over initial segment lengths after averaging over disorder. The proof first controls the weighted variation.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Comets and Yoshida**. Infinite-volume polymers. Comets and Yoshida, (2.3)–(2.4), p. 1751, (4.1)–(4.3), p. 1756, Proposition 4.3 and (4.7), pp. 1757–1758. Comparison from the recorded source review. The paper treats simple symmetric walk with stronger moment hypotheses. The uniform prefix estimate and the results on late meetings involve further arguments.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

## Proof idea

For a fixed observation time and site, factor the visit probability into a point-to-point term and a ratio of partition functions. Pass to the limits of the two partition functions. The limiting site probabilities sum to one, so pointwise convergence gives convergence in total variation.

## Lean implementation

The construction adapts Etienne Marion’s Mathlib measurability argument for trajectory laws. The library supplies the countable path, renewal and overlap steps.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/infinite.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.ae_tendsto_polymerVisitProbability_totalVariation.json)
