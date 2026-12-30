# Theorem 16.3 · Convergence in mean in total variation, uniformly over initial segment lengths

[Numbered index](../numbers.html#n16.3) · [DP, Theorem 16.3]

Reader’s guide · Infinite-volume polymer measures · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.polymerPrefixProbability_totalVariation_uniform
```

[Dependency map](../maps/DirectedPolymer.polymerPrefixProbability_totalVariation_uniform.html) · [Text](../maps/DirectedPolymer.polymerPrefixProbability_totalVariation_uniform.md) · [Data](../maps/DirectedPolymer.polymerPrefixProbability_totalVariation_uniform.json)

## Mathematical statement

**Assumptions**

Assume weak disorder at the given site and admissible β in an independent, identically distributed environment.

Assume weak disorder at x and start at (0,x). Let V be the sum of the absolute differences between the finite-volume and infinite-volume probabilities of all initial segments of length n with N = n + k. For each n and k, E[W∞ V] ≤ 2E[|W_k − W∞|]. As k tends to infinity, the supremum over n of E[V] tends to zero. Take the supremum after averaging over disorder.

## Comparison with the literature

**Corresponding formulation · Deduction**

Comets and Yoshida already take the supremum over prefix lengths after averaging. Bounding the two errors in their argument separately gives the factor two in the weighted estimate here.

[Comets and Yoshida (2006) · Proposition 4.3 and (4.7)](https://doi.org/10.1214/009117905000000828)

The supremum over prefix lengths already occurs in Comets and Yoshida, after averaging over the disorder. The explicit factor two here comes from bounding both errors in their proof by the same mean absolute error after the continuation. The variation is the sum of absolute differences.

[Compare by topic](../comparisons.html#n16.3)

## Setting and notation

- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- For the infinite-volume polymer use weak disorder. The decomposition of the limiting partition function itself precedes division by a positive limit.
- The full variation norm here sums absolute differences over all initial segments, without a factor of one half.
- A long continuation makes the mean error small for any initial segment length. This does not give a random supremum over lengths converging almost surely.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.InfiniteVolume.A8

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Donsker
import DirectedPolymer.AlmostSureInvariance
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem polymerPrefixProbability_totalVariation_uniform : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x),
  let ξ := fun η j => ω j η
  let variation := fun (n k : ℕ) (η : Ω) =>
    if hf : pointToPlanePartitionFunction p (gibbsFactor β (ξ η)) 0 (n+k)
        (Nat.zero_le _) x ≠ ∞ then
      ∑' a : PathIncrements d (n - 0),
        ENNReal.ofReal |(polymerPrefixProbability p (gibbsFactor β (ξ η)) 0 n (n+k)
          (Nat.zero_le _) (Nat.le_add_right _ _) x hf a).toReal -
          (infiniteVolumePolymerPrefixProbability p ν β hExp (ξ η) 0 n
            (Nat.zero_le _) x a).toReal|
    else 0
  let W := fun (η : Ω) => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (ξ η) x
  (∀ n k : ℕ, (∫⁻ η, W η * variation n k η ∂P) ≤ 2 *
    ∫⁻ η, ENNReal.ofReal |(normalizedPointToPlanePartitionFunction p ν β hExp
      (ξ η) 0 k (Nat.zero_le _) x).toReal - (W η).toReal| ∂P) ∧
  Tendsto (fun k => ⨆ n, ∫⁻ η, variation n k η ∂P) atTop (𝓝 0)
)
```

## Related results

- [Theorem 16.1 · Existence of the infinite-volume polymer measure](../results/DirectedPolymer.exists_infiniteVolumePolymerMeasure.md) · Infinite-volume polymer measures
- [Theorem 16.2 · Almost sure convergence in total variation on each fixed initial segment](../results/DirectedPolymer.ae_tendsto_polymerPrefixProbability_totalVariation.md) · Infinite-volume polymer measures
- [Theorem 17.16 · Transfer of convergence in law from the walk to infinite-volume polymer measures](../results/DirectedPolymer.infiniteVolumePolymerExpectation_tendsto_of_referenceWalk.md) · Invariance principles and Brownian motion
- [Theorem 17.18 · Infinite-volume path limit at a general spatial scale](../results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_tendsto.md) · Invariance principles and Brownian motion
- [Theorem 17.2 · Infinite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 16.13 · Almost sure convergence of visit probabilities at a fixed time](../results/DirectedPolymer.ae_tendsto_polymerVisitProbability_totalVariation.md) · Infinite-volume polymer measures

## Cite this result

[DP, Theorem 16.3] · `\cite[Theorem~16.3]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

### Citing the comparison

For uniform convergence in mean over prefix lengths see Comets and Yoshida (2006, Proposition 4.3 and (4.7)). We use the explicit weighted estimate in [DP, Theorem 16.3].

~~~tex
For uniform convergence in mean over prefix lengths see Comets and Yoshida~\cite[Proposition 4.3 and (4.7)]{CometsYoshida2006}. We use the explicit weighted estimate in~\cite[Theorem~16.3]{DirectedPolymer010}.
~~~

[Paper and library BibTeX](../citations/theorem-16.3.bib)

## Mathematical sources

[Find Theorem 16.3 in the bibliography](../bibliography.html?q=16.3)

- [Francis Comets, Nobuo Yoshida · Proposition 4.3 (CY06)](../bibliography.html#prop-4-3)

Comets and Yoshida already take the supremum over initial segment lengths after averaging over the environment. Their proof of (4.7) compares two mean errors. Bounding each by the mean error after the continuation gives the explicit factor two here.

**Comparison** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

§4, (4.1)–(4.3) and Proposition 4.1, p. 1756, Proposition 4.3 and (4.7), p. 1758

Proposition 4.3 already takes the supremum over initial segment lengths after averaging over disorder. The proof first controls the weighted variation.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Comets and Yoshida**. Infinite-volume polymers. Comets and Yoshida, (2.3)–(2.4), p. 1751, (4.1)–(4.3), p. 1756, Proposition 4.3 and (4.7), pp. 1757–1758. Comparison from the recorded source review. The paper treats simple symmetric walk with stronger moment hypotheses. The uniform prefix estimate and the results on late meetings involve further arguments.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

## Proof idea

Compare the masses of the initial segments before normalization. The difference of the normalizing constants is bounded by the sum of the absolute mass differences, giving the factor two. Independence of the future disorder and translation invariance reduce the mean of this sum to the mean error for a continuation of length k, regardless of the initial length. Where the limiting partition function is small, bound the sum of absolute probability differences by two. Elsewhere divide by a positive lower bound. This gives uniformity in the initial length after taking expectations.

## Lean implementation

The construction adapts Etienne Marion’s Mathlib measurability argument for trajectory laws. The library supplies the countable path, renewal and overlap steps.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/infinite.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.polymerPrefixProbability_totalVariation_uniform.json)
