# Theorem 16.15 · Uniform weighted bound on late meetings

[Numbered index](../numbers.html#n16.15) · [DP, Theorem 16.15]

Reader’s guide · Infinite-volume polymer measures · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.InfiniteVolume.C1
#check DirectedPolymer.weighted_expected_collision_count_tail_iSup
```

[Dependency map](../maps/DirectedPolymer.weighted_expected_collision_count_tail_iSup.html) · [Text](../maps/DirectedPolymer.weighted_expected_collision_count_tail_iSup.md) · [Data](../maps/DirectedPolymer.weighted_expected_collision_count_tail_iSup.json)

## Mathematical statement

**Assumptions**

Assume G < ∞ and σ(β)² G < 1. Fix the law of the walk, the disorder law and the admissible inverse temperature.

Assume G < ∞ and σ(β)² G < 1. Count meetings strictly after time m. For each N multiply the conditional expected count through N by W_N² and average over disorder. The supremum over N of these averages equals the infinite volume average weighted by W∞². It is the sum over times k > m and sites y of the expected squared normalized point-to-point partition functions from (0,x) to (k,y), divided by 1 − σ(β)² G. It is finite and tends to zero as m tends to infinity.

## Comparison with the literature

**Uniformity · Deduction**

Under the stated collision assumptions, the supremum over durations is taken after averaging the weighted late meeting count. The infinite-volume weighted mean gives its exact value.

[Compare by topic](../comparisons.html#n16.15)

## Setting and notation

- G is the expected number of meetings at positive times for two independent reference walks started together. The variance of one normalized weight is σ(β)².
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.
- W_n is the normalized partition function with free endpoint from the specified start. W∞ denotes its martingale limit. A single normalized site weight Y has mean one.

## Scope

- Meetings are counted after the starting time. The path expectation is conditional on the disorder. An outer mean or probability concerns the environment.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.InfiniteVolume.C1

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.InfiniteVolume.C1
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem weighted_expected_collision_count_tail_iSup : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  (hGreen : referenceWalkCollisionGreenFunction p < ∞)
  (hSmall : normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p < 1)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d),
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
  let late := fun (m : ℕ) (N : ℕ+) (η : Ω) =>
    ∑ k ∈ Finset.Ico m N.val, ∑' y,
      ENNReal.ofReal ((v N ⟨k+1, Nat.succ_pos k⟩ η y) ^ 2)
  let W := fun (N : ℕ+) (η : Ω) =>
    normalizedPointToPlanePartitionFunction p ν β hExp (ξ η) 0 N (Nat.zero_le _) x
  let WLimit := fun η => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (ξ η) x
  let tailMean := fun (m : ℕ) =>
    ∫⁻ η, (WLimit η)^2 * (∑' k : ℕ+, if m < k.val then
      ∑' y, ENNReal.ofReal ((vLimit k η y)^2) else 0) ∂P
  (∀ m : ℕ, (⨆ N : ℕ+, ∫⁻ η, (W N η)^2 * late m N η ∂P) = tailMean m ∧
    tailMean m = (1 - normalizedDisorderWeightVariance ν β hExp *
      referenceWalkCollisionGreenFunction p)⁻¹ *
      (∑' k : ℕ+, if m < k.val then
        ∑' y, ∫⁻ η, (normalizedPointToPointPartitionFunction p ν β hExp (ξ η)
          0 k (Nat.zero_le _) x y)^2 ∂P else 0) ∧
    tailMean m < ∞) ∧
  Tendsto tailMean atTop (𝓝 0)
)
```

## Related results

- [Theorem 16.14 · Almost sure convergence to the infinite-volume conditional mean meeting count](../results/DirectedPolymer.ae_tendsto_expected_collision_count_infiniteVolume.md) · Infinite-volume polymer measures
- [Theorem 16.16 · Weighted mean number of meetings in infinite volume](../results/DirectedPolymer.weighted_expected_collision_count_infiniteVolume.md) · Infinite-volume polymer measures
- [Theorem 16.1 · Existence of the infinite-volume polymer measure](../results/DirectedPolymer.exists_infiniteVolumePolymerMeasure.md) · Infinite-volume polymer measures
- [Theorem 16.2 · Almost sure convergence in total variation on each fixed initial segment](../results/DirectedPolymer.ae_tendsto_polymerPrefixProbability_totalVariation.md) · Infinite-volume polymer measures
- [Theorem 16.3 · Convergence in mean in total variation, uniformly over initial segment lengths](../results/DirectedPolymer.polymerPrefixProbability_totalVariation_uniform.md) · Infinite-volume polymer measures

## Cite this result

[DP, Theorem 16.15] · `\cite[Theorem~16.15]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 16.15 in the bibliography](../bibliography.html?q=16.15)

- [Francis Comets, Quansheng Liu · §1.2, (4)–(5), (9), p. 314, and Remark 1.2, p. 316 (CL17)](../bibliography.html#CL17-sg)
- [Francis Comets, Nobuo Yoshida · § 4 and § 5 (CY06)](../bibliography.html#r-count)

The infinite-volume law and the collision formula give separate comparisons. Extending control from a fixed prefix to late meetings uses a bound on the tail uniform in the terminal time.

**Comparison** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

§4, (4.1)–(4.3) and Proposition 4.1, p. 1756, Proposition 4.3 and (4.7), p. 1758

Proposition 4.3 already takes the supremum over initial segment lengths after averaging over disorder. The proof first controls the weighted variation.

**Two-walk background** · Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2)

Published version · §1.2, (4)–(5), (9), p. 314, and Remark 1.2, p. 316 · arXiv 1605.05108v2 · pp. 2–6 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (18)–(19) · The article and the earlier copy agree on the time convention. The initial meeting is counted in both.

The reference calculation averages the field for two independent reference walks. It does not by itself control probabilities under two normalized polymer laws, a maximum over durations or an infinite-volume polymer.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Comets and Yoshida**. Infinite-volume polymers. Comets and Yoshida, (2.3)–(2.4), p. 1751, (4.1)–(4.3), p. 1756, Proposition 4.3 and (4.7), pp. 1757–1758. Comparison from the recorded source review. The paper treats simple symmetric walk with stronger moment hypotheses. The uniform prefix estimate and the results on late meetings involve further arguments.

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://doi.org/10.1214/009117905000000828)

## Proof idea

Multiplication by the squared partition function cancels the visit probability denominators. Independence before and after a visit separates a squared point-to-point factor from a continuation second moment. As the horizon increases these second moments increase to their common supremum. Summability of the resulting series makes its tails vanish.

## Lean implementation

The construction adapts Etienne Marion’s Mathlib measurability argument for trajectory laws. The library supplies the countable path, renewal and overlap steps.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/infinite.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.weighted_expected_collision_count_tail_iSup.json)
