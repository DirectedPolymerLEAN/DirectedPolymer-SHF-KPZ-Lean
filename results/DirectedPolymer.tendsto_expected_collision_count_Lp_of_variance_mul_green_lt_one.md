# Theorem 13.28 · Convergence in Lʳ of the conditional mean meeting count for every r > 0

[Numbered index](../numbers.html#n13.28) · [DP, Theorem 13.28]

Reader’s guide · Spatial covariance and meetings of two paths · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.OverlapAndDowncrossing.A4
#check DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one
```

[Dependency map](../maps/DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one.html) · [Text](../maps/DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one.md) · [Data](../maps/DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one.json)

## Mathematical statement

**Assumptions**

Fix the walk law, the disorder law and an admissible inverse temperature β. Assume G < ∞ and σ(β)² G < 1. Assume also that the normalized site weight has a finite negative moment of order −q for some q > 0.

Given the environment, take two independent polymer paths of length N from the same fixed site. Let R_N be the conditional expected fraction of times at which they meet among times 1 through N. Their conditional expected number of meetings is N R_N. Let L be the almost sure limit of N R_N from [Theorem 13.25](../results/DirectedPolymer.ae_tendsto_expected_collision_count_of_variance_mul_green_lt_one.md). For each fixed r > 0, both N R_N and L belong to Lʳ, and E[|N R_N − L|^r] tends to zero as N tends to infinity. This includes 0 < r < 1.

## Comparison with the literature

**Deduction**

The additional step is to control the conditional means over all durations. Common constants for each starting site need not control a supremum over sites.

[Compare by topic](../comparisons.html#n13.28)

## Setting and notation

- G is the expected number of meetings at positive times for two independent reference walks started together. The variance of one normalized weight is σ(β)².
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- Keep the starting site fixed as the duration tends to infinity. The positive order r need not be smaller than q.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.OverlapAndDowncrossing.A4

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.OverlapAndDowncrossing.A4
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  (q : ℝ) (hq : 0 < q)
  (hNeg : Integrable (fun y => (normalizedDisorderWeight ν β hExp y).val ^ (-q)) ν)
  (hGreen : referenceWalkCollisionGreenFunction p < ∞)
  (hSmall : normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p < 1)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d)
  (r : ℝ) (hr : 0 < r),
  let w := fun η => gibbsFactor β (fun j => ω j η)
  let R := fun (N : ℕ+) η =>
    if hf : pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞ then
      expectedIntervalOverlap p (w η) 0 N (Nat.zero_le _) x hf 1 N
        (Nat.zero_le _) N.property le_rfl
    else 0
  let expectedCount := fun (N : ℕ+) η => (N : ℝ) * R N η
  let limit := fun η => Filter.liminf (fun N : ℕ+ => expectedCount N η) atTop
  (∀ N : ℕ+, MemLp (expectedCount N) (ENNReal.ofReal r) P) ∧
    MemLp limit (ENNReal.ofReal r) P ∧
    Tendsto (fun N : ℕ+ => eLpNorm (expectedCount N - limit) (ENNReal.ofReal r) P)
      atTop (𝓝 0)
)
```

## Related results

- [Theorem 16.14 · Almost sure convergence to the infinite-volume conditional mean meeting count](../results/DirectedPolymer.ae_tendsto_expected_collision_count_infiniteVolume.md) · Infinite-volume polymer measures
- [Theorem 16.19 · Almost sure convergence of visit probabilities in ℓ² over times and sites](../results/DirectedPolymer.ae_tendsto_polymerVisitProbability_sum_squared_error_zero.md) · Infinite-volume polymer measures
- [Theorem 13.25 · Almost sure convergence of the conditional mean meeting count](../results/DirectedPolymer.ae_tendsto_expected_collision_count_of_variance_mul_green_lt_one.md) · Spatial covariance and meetings of two paths
- [Theorem 13.26 · Almost sure boundedness of the conditional mean meeting counts](../results/DirectedPolymer.ae_iSup_expected_collision_count_lt_top_of_variance_mul_green_lt_one.md) · Spatial covariance and meetings of two paths
- [Theorem 13.27 · Exponential tail of the maximal conditional mean meeting count](../results/DirectedPolymer.measure_iSup_expected_collision_count_ge_le.md) · Spatial covariance and meetings of two paths
- [Theorem 13.1 · Mixed second moment for unequal durations](../results/DirectedPolymer.normalizedPointToPlane_mixed_second_moment.md) · Spatial covariance and meetings of two paths
- [Theorem 13.2 · Spatial covariance decay uniform over both durations](../results/DirectedPolymer.normalizedPointToPlane_covariance_tendsto_zero_uniformly.md) · Spatial covariance and meetings of two paths
- [Theorem 13.3 · Expected full-path overlap of order 1/N for a polymer of length N](../results/DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds.md) · Spatial covariance and meetings of two paths

## Cite this result

[DP, Theorem 13.28] · `\cite[Theorem~13.28]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 13.28 in the bibliography](../bibliography.html?q=13.28)

- [Francis Comets, Quansheng Liu · §1.2, (4)–(5), (9), p. 314, and Remark 1.2, p. 316 (CL17)](../bibliography.html#CL17-sg)
- [Francis Comets, Nobuo Yoshida · § 4 and § 5 (CY06)](../bibliography.html#r-count)
- [Stefan Junk · Theorem 1.1(iii), (6), p. 1090, Theorem 2.1(iv), (8), (13)–(14), pp. 1091–1092, and proof p. 1095 (Jun22)](../bibliography.html#Jun22-se)

Almost sure convergence is supplemented by a tail bound for the supremum. This bounds the expectation of any fixed positive power of the absolute error, including powers smaller than one.

**Two-walk background** · Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2)

Published version · §1.2, (4)–(5), (9), p. 314, and Remark 1.2, p. 316 · arXiv 1605.05108v2 · pp. 2–6 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (18)–(19) · The article and the earlier copy agree on the time convention. The initial meeting is counted in both.

The reference calculation averages the field for two independent reference walks. It does not by itself control probabilities under two normalized polymer laws, a maximum over durations or an infinite-volume polymer.

**Comparison** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

§4, (4.1)–(4.3) and Proposition 4.1, p. 1756, Proposition 4.3 and (4.7), p. 1758

Proposition 4.3 already takes the supremum over initial segment lengths after averaging over disorder. The proof first controls the weighted variation.

**Negative moment comparison** · Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · Published text · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1)

Published version · Theorem 1.1(iii), (6), p. 1090, Theorem 2.1(iv), (8), (13)–(14), pp. 1091–1092, and proof p. 1095 · arXiv 2105.03107v1 · Theorem 1.1(ii), (6), p. 3, Theorem 2.1(iv), (8), (13)–(14), p. 4, and proof p. 6 · The negative moment implication moves from (ii) to (iii) in Theorem 1.1. The martingale version remains Theorem 2.1(iv).

The library deduces convergence in Lᵖ for every p > 0 from almost sure convergence and an integrable bound for the supremum raised to that power. The martingale comparison supplies context for control of small denominators.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Comets and Liu · Comets and Yoshida · Junk**. Meetings and downcrossings. Comets and Liu, (4)–(5) and (9), p. 314 · Comets and Yoshida, Propositions 4.1 and 4.3, pp. 1756, 1758 · Junk, (19), p. 1094, and Theorem 2.1(iv), p. 1092. Comparison from the recorded source review. A positive infimum suffices to keep the denominator away from zero in a fixed environment. Quantitative control of small denominators is a separate issue. The tail estimate for the supremum assumes a negative moment of the site weight.

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

- Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1) · [Passage](https://doi.org/10.1007/s00220-021-04259-9)

## Proof idea

The exponential tail of the supremum gives it finite moments of every positive order. The same supremum bounds the almost sure limit. Apply dominated convergence to the stated power of the absolute difference.

## Lean implementation

The proof uses local infinite-volume meeting estimates and negative moment bounds.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/mixed.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one.json)
