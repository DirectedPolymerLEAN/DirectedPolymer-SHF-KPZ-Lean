# Theorem 13.26 · Almost sure boundedness of the conditional mean meeting counts

[Numbered index](../numbers.html#n13.26) · [DP, Theorem 13.26]

Reader’s guide · Spatial covariance and meetings of two paths · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.OverlapAndDowncrossing.A2
#check DirectedPolymer.ae_iSup_expected_collision_count_lt_top_of_variance_mul_green_lt_one
```

[Dependency map](../maps/DirectedPolymer.ae_iSup_expected_collision_count_lt_top_of_variance_mul_green_lt_one.html) · [Text](../maps/DirectedPolymer.ae_iSup_expected_collision_count_lt_top_of_variance_mul_green_lt_one.md) · [Data](../maps/DirectedPolymer.ae_iSup_expected_collision_count_lt_top_of_variance_mul_green_lt_one.json)

## Mathematical statement

**Assumptions**

Fix the walk law, the disorder law and an admissible inverse temperature β. Assume G < ∞ and σ(β)² G < 1.

Given the environment, take two independent polymer paths of length N from the same fixed site. Let R_N be the conditional expected fraction of times at which they meet among times 1 through N. Their conditional expected number of meetings is N R_N. Almost surely, a single finite bound holds for N R_N for all N ≥ 1. The bound may depend on the environment and the starting site.

## Comparison with the literature

**Deduction · Manuscript comparison**

Convergence of the conditional means needs estimates for two paths. The resulting almost sure bound at a fixed start can depend on the environment.

**Outstanding reference question**

- Check the numbering and pages against the posted arXiv version when it appears.

[Compare by topic](../comparisons.html#n13.26)

## Setting and notation

- G is the expected number of meetings at positive times for two independent reference walks started together. The variance of one normalized weight is σ(β)².
- The environment consists of independent copies of the disorder at space-time sites. Admissibility of β means that the exponential moment at β is finite.

## Scope

- No negative moment of the site weight is required. The starting site stays fixed as the duration varies.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.OverlapAndDowncrossing.A2

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.OverlapAndDowncrossing.A2
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem ae_iSup_expected_collision_count_lt_top_of_variance_mul_green_lt_one : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  (hGreen : referenceWalkCollisionGreenFunction p < ∞)
  (hSmall : normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p < 1)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d),
  let w := fun η => gibbsFactor β (fun j => ω j η)
  let R := fun (N : ℕ+) η =>
    if hf : pointToPlanePartitionFunction p (w η) 0 N (Nat.zero_le _) x ≠ ∞ then
      expectedIntervalOverlap p (w η) 0 N (Nat.zero_le _) x hf 1 N
        (Nat.zero_le _) N.property le_rfl
    else 0
  ∀ᵐ η ∂P, (⨆ N : ℕ+, ENNReal.ofReal ((N : ℝ) * R N η)) < ∞
)
```

## Related results

- [Theorem 16.14 · Almost sure convergence to the infinite-volume conditional mean meeting count](../results/DirectedPolymer.ae_tendsto_expected_collision_count_infiniteVolume.md) · Infinite-volume polymer measures
- [Theorem 16.19 · Almost sure convergence of visit probabilities in ℓ² over times and sites](../results/DirectedPolymer.ae_tendsto_polymerVisitProbability_sum_squared_error_zero.md) · Infinite-volume polymer measures
- [Theorem 13.25 · Almost sure convergence of the conditional mean meeting count](../results/DirectedPolymer.ae_tendsto_expected_collision_count_of_variance_mul_green_lt_one.md) · Spatial covariance and meetings of two paths
- [Theorem 13.27 · Exponential tail of the maximal conditional mean meeting count](../results/DirectedPolymer.measure_iSup_expected_collision_count_ge_le.md) · Spatial covariance and meetings of two paths
- [Theorem 13.28 · Convergence in Lʳ of the conditional mean meeting count for every r > 0](../results/DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one.md) · Spatial covariance and meetings of two paths
- [Theorem 13.1 · Mixed second moment for unequal durations](../results/DirectedPolymer.normalizedPointToPlane_mixed_second_moment.md) · Spatial covariance and meetings of two paths
- [Theorem 13.2 · Spatial covariance decay uniform over both durations](../results/DirectedPolymer.normalizedPointToPlane_covariance_tendsto_zero_uniformly.md) · Spatial covariance and meetings of two paths
- [Theorem 13.3 · Expected full-path overlap of order 1/N for a polymer of length N](../results/DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds.md) · Spatial covariance and meetings of two paths

## Cite this result

[DP, Theorem 13.26] · `\cite[Theorem~13.26]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 13.26 in the bibliography](../bibliography.html?q=13.26)

- [Francis Comets, Quansheng Liu · §1.2, (4)–(5), (9), p. 314, and Remark 1.2, p. 316 (CL17)](../bibliography.html#CL17-sg)
- [Francis Comets, Nobuo Yoshida · § 4 and § 5 (CY06)](../bibliography.html#r-count)
- [Stefan Junk · (19), p. 1094, and proof of Theorem 2.1(iv), p. 1095 (Jun22)](../bibliography.html#Jun22-sg)
- [Path Overlap submission · Equations (1.11) and (1.13), pp. 3 and 5 (MS)](../bibliography.html#ms-ref-13-22)

For each fixed starting site the bound may depend on the environment. It follows from the almost sure convergence of the conditional expected counts.

Li, Sun, Wei and Zhang, submission copy, Equations (1.11) and (1.13), pp. 3 and 5. The library’s almost sure bound on the conditional mean meeting count is uniform in the duration and may depend on the disorder realization. The qualitative limit in (1.13) concerns a different average.

**Two-walk background** · Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2)

Published version · §1.2, (4)–(5), (9), p. 314, and Remark 1.2, p. 316 · arXiv 1605.05108v2 · pp. 2–6 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (18)–(19) · The article and the earlier copy agree on the time convention. The initial meeting is counted in both.

The reference calculation averages the field for two independent reference walks. It does not by itself control probabilities under two normalized polymer laws, a maximum over durations or an infinite-volume polymer.

**Comparison** · Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

§4, (4.1)–(4.3) and Proposition 4.1, p. 1756, Proposition 4.3 and (4.7), p. 1758

Proposition 4.3 already takes the supremum over initial segment lengths after averaging over disorder. The proof first controls the weighted variation.

**Positive martingale limit** · Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · Published text · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1)

Published version · (19), p. 1094, and proof of Theorem 2.1(iv), p. 1095 · arXiv 2105.03107v1 · (19), p. 5, and proof of Theorem 2.1(iv), p. 6 · Equation (19) concerns positivity, a weaker requirement than the quantitative estimate (14).

At a fixed start almost sure convergence to a finite limit as duration increases gives a finite random upper bound. Junk’s observation about the positive infimum concerns only the denominator. No negative moment is assumed here.

**Source status** · The comparison uses the submission copy checked on 29 December 2026. Page numbers may change in the posted paper.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Comets and Liu · Comets and Yoshida · Junk**. Meetings and downcrossings. Comets and Liu, (4)–(5) and (9), p. 314 · Comets and Yoshida, Propositions 4.1 and 4.3, pp. 1756, 1758 · Junk, (19), p. 1094, and Theorem 2.1(iv), p. 1092. Comparison from the recorded source review. A positive infimum suffices to keep the denominator away from zero in a fixed environment. Quantitative control of small denominators is a separate issue. The tail estimate for the supremum assumes a negative moment of the site weight.

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

- Francis Comets, Nobuo Yoshida · [Directed polymers in random environment are diffusive at weak disorder](https://doi.org/10.1214/009117905000000828) · [The Annals of Probability 34(5) (2006), 1746–1770](https://doi.org/10.1214/009117905000000828) · [arXiv math/0411223v2](https://arxiv.org/pdf/math/0411223v2) · [Article text](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf) · [Passage](https://sites.math.northwestern.edu/~auffing/papers/CometsYoshida.pdf)

- Stefan Junk · [New Characterization of the Weak Disorder Phase of Directed Polymers in Bounded Random Environments](https://doi.org/10.1007/s00220-021-04259-9) · [Communications in Mathematical Physics 389(2) (2022), 1087–1097](https://doi.org/10.1007/s00220-021-04259-9) · [arXiv 2105.03107v1](https://arxiv.org/pdf/2105.03107v1) · [Passage](https://doi.org/10.1007/s00220-021-04259-9)

## Proof idea

Apply almost sure convergence to the conditional mean count. On every path of the environment where the limit is finite, the sequence is bounded, including its finitely many initial values.

## Lean implementation

The proof uses local infinite-volume meeting estimates and negative moment bounds.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/mixed.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.ae_iSup_expected_collision_count_lt_top_of_variance_mul_green_lt_one.json)
