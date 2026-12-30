# Theorem 16.1 · Existence of the infinite-volume polymer measure

[Numbered index](../numbers.html#n16.1) · [DP, Theorem 16.1]

Reader’s guide · Infinite-volume polymer measures · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.exists_infiniteVolumePolymerMeasure
```

[Dependency map](../maps/DirectedPolymer.exists_infiniteVolumePolymerMeasure.html) · [Text](../maps/DirectedPolymer.exists_infiniteVolumePolymerMeasure.md) · [Data](../maps/DirectedPolymer.exists_infiniteVolumePolymerMeasure.json)

## Mathematical statement

**Assumptions**

Assume weak disorder at the given site and admissible β in an independent, identically distributed environment.

Under weak disorder, for each start there is a probability law on infinite sequences of increments depending measurably on the environment. Almost surely the initial segment probabilities determine this law uniquely and its position probabilities are the stated transitions. For two independent paths sampled from this same conditional law, the expected number of meetings at positive elapsed times is the sum of their squares over times and sites. It may be infinite.

## Comparison with the literature

**Different setting**

The finite and infinite transition formulas of Comets and Yoshida are the comparison. Countably many starting sites and fixed prefixes may be handled on a common event.

[Compare by topic](../comparisons.html#n16.1)

## Setting and notation

- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- For the infinite-volume polymer use weak disorder. The decomposition of the limiting partition function itself precedes division by a positive limit.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.InfiniteVolume.A6

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Donsker
import DirectedPolymer.AlmostSureInvariance
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem exists_infiniteVolumePolymerMeasure : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x),
  ∀ (m : ℕ) (y : LatticeSite d),
  ∃ κ : Kernel Ω (ℕ → LatticeSite d), IsMarkovKernel κ ∧
    ∀ᵐ η ∂P,
      let ξ := fun j => ω j η
      let μ := infiniteVolumePolymerPrefixProbability p ν β hExp ξ
      let transition := infiniteVolumePolymerTransitionProbability p ν β hExp ξ
      let S := fun (b : ℕ → LatticeSite d) (j : ℕ) => y + ∑ i ∈ Finset.range j, b i
      (∀ (n : ℕ) (hmn : m ≤ n) (a : PathIncrements d (n - m)),
        κ η {b | ∀ i : Fin (n - m), b i.val = a i} = μ m n hmn y a) ∧
      (∀ ρ : Measure (ℕ → LatticeSite d), IsProbabilityMeasure ρ →
        (∀ (n : ℕ) (hmn : m ≤ n) (a : PathIncrements d (n - m)),
          ρ {b | ∀ i : Fin (n - m), b i.val = a i} = μ m n hmn y a) → ρ = κ η) ∧
      (∀ (n : ℕ) (hmn : m ≤ n) (z : LatticeSite d),
        κ η {b | S b (n - m) = z} = transition m n hmn y z) ∧
      (∫⁻ b, ∑' j : ℕ+, (if S b.1 j.val = S b.2 j.val then (1 : ℝ≥0∞) else 0)
        ∂((κ η).prod (κ η))) =
        ∑' j : ℕ+, ∑' z, (transition m (m + j.val) (Nat.le_add_right m _) y z) ^ 2
)
```

## Related results

- [Theorem 16.2 · Almost sure convergence in total variation on each fixed initial segment](../results/DirectedPolymer.ae_tendsto_polymerPrefixProbability_totalVariation.md) · Infinite-volume polymer measures
- [Theorem 16.3 · Convergence in mean in total variation, uniformly over initial segment lengths](../results/DirectedPolymer.polymerPrefixProbability_totalVariation_uniform.md) · Infinite-volume polymer measures
- [Theorem 17.16 · Transfer of convergence in law from the walk to infinite-volume polymer measures](../results/DirectedPolymer.infiniteVolumePolymerExpectation_tendsto_of_referenceWalk.md) · Invariance principles and Brownian motion
- [Theorem 17.18 · Infinite-volume path limit at a general spatial scale](../results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_tendsto.md) · Invariance principles and Brownian motion
- [Theorem 17.2 · Infinite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 16.12 · Finite-volume initial segment probability as a partition function ratio](../results/DirectedPolymer.polymerPrefixProbability_eq_partition_function_ratio.md) · Infinite-volume polymer measures

## Cite this result

[DP, Theorem 16.1] · `\cite[Theorem~16.1]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 16.1 in the bibliography](../bibliography.html?q=16.1)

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

Use consistency of the finite initial segment laws to construct a measurable probability kernel on infinite increment sequences. Cylinder probabilities determine the law. Sum over segments with a given endpoint to obtain the transition probabilities. For two independent samples, sum the squared position probabilities to count expected meetings.

## Lean implementation

The construction adapts Etienne Marion’s Mathlib measurability argument for trajectory laws. The library supplies the countable path, renewal and overlap steps.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/infinite.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.exists_infiniteVolumePolymerMeasure.json)
