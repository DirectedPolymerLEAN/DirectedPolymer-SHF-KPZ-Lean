# Theorem 13.13 · Renewal representation of the second moment

[Numbered index](../numbers.html#n13.13) · [DP, Theorem 13.13]

Reader’s guide · Spatial covariance and meetings of two paths · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.RenewalMoments.M5_2
#check DirectedPolymer.normalizedPointToPlane_second_moments_eq_renewal_sums
```

[Dependency map](../maps/DirectedPolymer.normalizedPointToPlane_second_moments_eq_renewal_sums.html) · [Text](../maps/DirectedPolymer.normalizedPointToPlane_second_moments_eq_renewal_sums.md) · [Data](../maps/DirectedPolymer.normalizedPointToPlane_second_moments_eq_renewal_sums.json)

## Mathematical statement

**Assumptions**

Fix a lattice increment law, a starting site and an admissible β. Require independent copies of the disorder, finite σ(β)² and two times with 0 ≤ s ≤ t.

The normalized partition function from time zero to t has second moment b_t. For a second variable, run the reference walk for s steps and average the partition function from s to t against its position at s. Its second moment is 1 + σ(β)² ∑ u_r b_(t−r) over s < r ≤ t. Both variables are square integrable.

## Comparison with the literature

**Choice of convention**

The renewal gaps between selected meetings are positive. An initial meeting rewarded in the comparison formula must be accounted for separately.

[Compare by topic](../comparisons.html#n13.13)

## Setting and notation

- Let u_r be the probability that two independent reference walks starting together meet at time r. Write σ(β)² for the variance of a normalized site weight.
- The renewal mass starts at U_0 = 1. For j ≥ 1, U_j = σ(β)² ∑ u_r U_(j−r) over 1 ≤ r ≤ j. Set b_t = ∑ U_j over 0 ≤ j ≤ t.

## Scope

- This is an exact finite-time formula. No strict second-moment inequality is needed. Setting s = 0 recovers the ordinary second moment. Setting s = t gives one.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.RenewalMoments.M5_2

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.RenewalMoments.M5_2
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedPointToPlane_second_moments_eq_renewal_sums : (
∀ {d : ℕ+} {Ω : Type uΩ} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hσ : normalizedDisorderWeightVariance ν β hExp < ⊤)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (s t : ℕ) (hs : s ≤ t) (x : LatticeSite d),
  let σSq := (normalizedDisorderWeightVariance ν β hExp).toReal
  let u := fun r : ℕ => (referenceWalkCollisionProbability p r).toReal
  let U := fun j : ℕ =>
    renewalMassFunction (fun _ r => σSq * u (r : ℕ)) 0 j (Nat.zero_le j)
  let b := fun j : ℕ => ∑ k ∈ Finset.range (j + 1), U k
  let Z := fun η : Ω =>
    normalizedPointToPlanePartitionFunction p ν β hExp
      (fun i => ω i η) 0 t (Nat.zero_le t) x
  let Zhat := fun η : Ω =>
    ∑' y : LatticeSite d, referenceWalkTransitionProbability p 0 s (Nat.zero_le s) x y *
      normalizedPointToPlanePartitionFunction p ν β hExp (fun i => ω i η) s t hs y
  MemLp (fun η => (Z η).toReal) 2 P ∧ MemLp (fun η => (Zhat η).toReal) 2 P ∧
  (∫⁻ η, (Z η) ^ 2 ∂P) = ENNReal.ofReal (b t) ∧
  (∫⁻ η, (Zhat η) ^ 2 ∂P) =
    ENNReal.ofReal (1 + σSq * ∑ r ∈ Finset.Icc (s + 1) t, u r * b (t - r)) ∧
  (∫ η, (Z η).toReal ^ 2 ∂P) = b t ∧
  (∫ η, (Zhat η).toReal ^ 2 ∂P) =
    1 + σSq * ∑ r ∈ Finset.Icc (s + 1) t, u r * b (t - r)
)
```

## Related results

- [Theorem 18.2 · Polynomial chaos expansion of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.md) · Polynomial chaos and the polymer expansion
- [Theorem 18.3 · Second moment at a fixed degree of the polymer expansion](../results/DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md) · Polynomial chaos and the polymer expansion
- [Definition 18.1 · Polynomial chaos in mean square](../results/DirectedPolymer.HasPolynomialChaos.md) · Polynomial chaos and the polymer expansion
- [Theorem 18.13 · Decomposition into homogeneous components](../results/DirectedPolymer.HasPolynomialChaos.exists_homogeneous.md) · Polynomial chaos and the polymer expansion
- [Theorem 13.1 · Mixed second moment for unequal durations](../results/DirectedPolymer.normalizedPointToPlane_mixed_second_moment.md) · Spatial covariance and meetings of two paths
- [Theorem 13.12 · Mixed second moment for two starting distributions](../results/DirectedPolymer.normalizedPointToPlane_averaged_mixed_second_moment.md) · Spatial covariance and meetings of two paths
- [Theorem 13.14 · Transition-averaged mixed second moments and covariance](../results/DirectedPolymer.normalizedPointToPlane_transition_averaged_mixed_second_moment_and_covariance.md) · Spatial covariance and meetings of two paths
- [Theorem 13.2 · Spatial covariance decay uniform over both durations](../results/DirectedPolymer.normalizedPointToPlane_covariance_tendsto_zero_uniformly.md) · Spatial covariance and meetings of two paths

## Cite this result

[DP, Theorem 13.13] · `\cite[Theorem~13.13]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 13.13 in the bibliography](../bibliography.html?q=13.13)

- [Francesco Caravenna, Francesca Cottini, Maurizia Rossi · Equations (3.1)–(3.4) and Remark 3.1 (CCR25)](../bibliography.html#CCR25-r2)
- [Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · Equation (2.7) and the expansion in Section 4 (CSZ17b)](../bibliography.html#CSZ17b-r2)
- [Francis Comets, Quansheng Liu · §1.2, (4), (9)–(10), pp. 314–315, and Remark 1.2, p. 316 (CL17)](../bibliography.html#CL17-sf)

The gaps between selected meetings are strictly positive. In the delayed formula the walk starts at time zero and the disorder acts only after the cutoff. Comets and Liu include a meeting at time zero in their exponential reward.

**From selected visits to renewal sums** · Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [Universality in marginally relevant disordered systems](https://doi.org/10.1214/17-aap1276) · [The Annals of Applied Probability 27(5) (2017), 3050–3112](https://doi.org/10.1214/17-aap1276) · Published text · [arXiv 1510.06287v3](https://arxiv.org/pdf/1510.06287v3)

Published version · (2.1), p. 3055, (2.7), p. 3057, (4.1)–(4.2), p. 3069, and (6.4), p. 3082 · arXiv 1510.06287v3 · (2.1), p. 5, (2.7), p. 7, (4.1)–(4.2), p. 16, and (6.4), p. 27 · In both versions (6.4) also considers a larger set of gaps. That enlarged sum is not the exact finite-duration renewal sum.

The expansion and the squared transition kernels supply the ingredients. For the exact finite-duration formula the positive gaps must fit into the duration together. With no disorder through a cutoff time, only the first selected meeting must be after that cutoff. The library sums the remaining gaps by renewal.

**Earlier calculation** · Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2)

Published version · §1.2, (4), (9)–(10), pp. 314–315, and Remark 1.2, p. 316 · arXiv 1605.05108v2 · pp. 2–6 · (3)–(4), (7)–(11), Remark 1.2 and Proposition 2.1, (18)–(19) · The article and the earlier copy agree on the time convention. The initial meeting is counted in both.

The exponential reward counts all meetings, including time zero. The renewal expansion here selects subsets of positive-time meetings and records their successive gaps.

**Walk before the first active layer** · Francesco Caravenna, Francesca Cottini, Maurizia Rossi · [Quasi-critical fluctuations for 2D directed polymers](https://doi.org/10.1214/25-aap2182) · [The Annals of Applied Probability 35(4) (2025), 2604–2643](https://doi.org/10.1214/25-aap2182) · Published text · [arXiv 2307.02453v3](https://arxiv.org/pdf/2307.02453v3)

Published version · (2.2), p. 2609, (3.4), p. 2612, Remark 3.1, p. 2613, and (3.13)–(3.14), p. 2614 · arXiv 2307.02453v3 · (2.2), p. 7, (3.4) and Remark 3.1, p. 10, and (3.13)–(3.14), p. 12 · Both versions keep the start at time zero when the weights are restricted to a later interval.

Equation (2.2) gives the planar model with an initial unweighted walk. The second moment calculation in (3.14) averages starting sites and centers the variable. Here a fixed start gives the positive-time meeting kernel even for the first selected time. The squared mean contributes one.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Caravenna, Sun and Zygouras · Comets and Liu · Caravenna, Cottini and Rossi**. Renewal sums for the second moment. Caravenna, Sun and Zygouras, (4.1)–(4.2), p. 3069, and (6.4), p. 3082 · Comets and Liu, (4)–(5), p. 314 · Caravenna, Cottini and Rossi, (2.2), p. 2609, (3.4), p. 2612, and (3.14), p. 2614. Comparison from the recorded source review. When the disorder starts later, first average over the walk’s position at the cutoff. The first selected meeting is after that time and is measured from time zero. Each subsequent factor depends on the gap from the preceding selected meeting.

- Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [Universality in marginally relevant disordered systems](https://doi.org/10.1214/17-aap1276) · [The Annals of Applied Probability 27(5) (2017), 3050–3112](https://doi.org/10.1214/17-aap1276) · [arXiv 1510.06287v3](https://arxiv.org/pdf/1510.06287v3) · [Passage](https://doi.org/10.1214/17-aap1276)

- Francis Comets, Quansheng Liu · [Rate of convergence for polymers in a weak disorder](https://doi.org/10.1016/j.jmaa.2017.05.043) · [Journal of Mathematical Analysis and Applications 455(1) (2017), 312–335](https://doi.org/10.1016/j.jmaa.2017.05.043) · [arXiv 1605.05108v2](https://arxiv.org/pdf/1605.05108v2) · [Article text](https://www.sciencedirect.com/science/article/pii/S0022247X17305036) · [Passage](https://www.sciencedirect.com/science/article/pii/S0022247X17305036)

- Francesco Caravenna, Francesca Cottini, Maurizia Rossi · [Quasi-critical fluctuations for 2D directed polymers](https://doi.org/10.1214/25-aap2182) · [The Annals of Applied Probability 35(4) (2025), 2604–2643](https://doi.org/10.1214/25-aap2182) · [arXiv 2307.02453v3](https://arxiv.org/pdf/2307.02453v3) · [Passage](https://doi.org/10.1214/25-aap2182)

## Proof idea

Apply the mixed moment formula to two walks with the same starting site and cutoff. The meeting probability then depends only on the meeting time. The resulting sum is the renewal formula with meetings restricted to times after the cutoff. At cutoff zero it gives the ordinary second moment. Finiteness of both sums gives square integrability.

## Lean implementation

The implementation uses the library’s renewal calculations and earlier proof precedents in Scott Armstrong’s Critical2DKPZ.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/mixed.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedPointToPlane_second_moments_eq_renewal_sums.json)
