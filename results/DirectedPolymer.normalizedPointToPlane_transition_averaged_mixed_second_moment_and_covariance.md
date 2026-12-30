# Theorem 13.14 · Transition-averaged mixed second moments and covariance

[Numbered index](../numbers.html#n13.14) · [DP, Theorem 13.14]

Reader’s guide · Spatial covariance and meetings of two paths · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.TransitionAveragedMoments.M1
#check DirectedPolymer.normalizedPointToPlane_transition_averaged_mixed_second_moment_and_covariance
```

[Dependency map](../maps/DirectedPolymer.normalizedPointToPlane_transition_averaged_mixed_second_moment_and_covariance.html) · [Text](../maps/DirectedPolymer.normalizedPointToPlane_transition_averaged_mixed_second_moment_and_covariance.md) · [Data](../maps/DirectedPolymer.normalizedPointToPlane_transition_averaged_mixed_second_moment_and_covariance.json)

## Mathematical statement

**Assumptions**

Use independent disorder with common law ν and an admissible β. Fix starting sites x and y, cutoffs s and t and a common terminal time n with s ≤ n and t ≤ n.

Run each reference walk from its own starting site up to its cutoff, then average the remaining partition function over the walk position there. The mixed moment of these two averages is one plus the sum, over max(s,t) < r ≤ n, of σ(β)² q_r(x,y) b_(n−r). If σ(β)² is finite or every meeting probability in the sum is zero, the product is integrable and the covariance of the two averages is the stated sum.

## Comparison with the literature

**Different setting**

Caravenna, Sun and Zygouras compute a variance with one starting profile and omit the terminal layer. Berger and coauthors already allow two starting sites at a common cutoff and include the terminal layer. The library allows unequal cutoffs, general lattice increments and a general admissible disorder law.

**Outstanding reference question**

- For works marked “publication unconfirmed”, the references identify the preprint versions used. The search on 28 December 2026 did not establish a published version.

[Compare by topic](../comparisons.html#n13.14)

## Setting and notation

- The variance of the normalized site weight is σ(β)². The probability that independent reference walks started at x and y meet at time r is q_r(x,y). The single-start second moment over k steps is b_k.

## Scope

- The mixed moment formula uses extended nonnegative integrals and allows infinite variance. The additional condition applies to the real covariance conclusion.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.TransitionAveragedMoments.M1

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.TransitionAveragedMoments.M1
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem normalizedPointToPlane_transition_averaged_mixed_second_moment_and_covariance : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (s t n : ℕ) (hs : s ≤ n) (ht : t ≤ n) (x y : LatticeSite d),
  let χ := normalizedDisorderWeightVariance ν β hExp
  let b : ℕ → ℝ≥0∞ := fun j =>
    ∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
      (fun i => ω i η) 0 j (Nat.zero_le j) 0) ^ 2 ∂P
  let W := fun (k : ℕ) (hk : k ≤ n) (z : LatticeSite d) (η : Ω) =>
    ∑' v : LatticeSite d, referenceWalkTransitionProbability p 0 k (Nat.zero_le k) z v *
      normalizedPointToPlanePartitionFunction p ν β hExp (fun i => ω i η) k n hk v
  let I := Finset.Icc (max s t + 1) n
  let q := referenceWalkCollisionProbabilityFromSites p x y
  let C := χ * ∑ r ∈ I, q r * b (n - r)
  let X := fun η => (W s hs x η).toReal
  let Y := fun η => (W t ht y η).toReal
  (∫⁻ η, W s hs x η * W t ht y η ∂P) = 1 + C ∧
    ((χ < ⊤ ∨ ∀ r ∈ I, q r = 0) →
      C < ⊤ ∧ Integrable (fun η => X η * Y η) P ∧ cov[X, Y; P] = C.toReal)
)
```

## Related results

- [Theorem 13.1 · Mixed second moment for unequal durations](../results/DirectedPolymer.normalizedPointToPlane_mixed_second_moment.md) · Spatial covariance and meetings of two paths
- [Theorem 13.11 · Limiting spatial covariance and a finite-time error bound](../results/DirectedPolymer.normalizedPointToPlane_covariance_limit_and_error.md) · Spatial covariance and meetings of two paths
- [Theorem 13.2 · Spatial covariance decay uniform over both durations](../results/DirectedPolymer.normalizedPointToPlane_covariance_tendsto_zero_uniformly.md) · Spatial covariance and meetings of two paths
- [Theorem 13.13 · Renewal representation of the second moment](../results/DirectedPolymer.normalizedPointToPlane_second_moments_eq_renewal_sums.md) · Spatial covariance and meetings of two paths
- [Theorem 13.3 · Expected full-path overlap of order 1/N for a polymer of length N](../results/DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds.md) · Spatial covariance and meetings of two paths
- [Theorem 13.10 · Spatial covariance of normalized partition functions at finite durations](../results/DirectedPolymer.normalizedPointToPlane_covariance.md) · Spatial covariance and meetings of two paths

## Cite this result

[DP, Theorem 13.14] · `\cite[Theorem~13.14]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 13.14 in the bibliography](../bibliography.html?q=13.14)

- [Quentin Berger and coauthors · (1.3), p. 3, (2.5), p. 10, and the display before (4.2) and (4.2), p. 19 (BCC+26)](../bibliography.html#BCC+26-sb)
- [Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · Equations (2.1), (2.6), (2.8), (2.12) and (3.2)–(3.3) (CSZ19a)](../bibliography.html#CSZ19a-r1)

Suppose the first cutoff is no later than the second, interchanging the walks if necessary. Condition on the disorder after the second cutoff through the common terminal time. The normalized weights between the cutoffs have conditional mean one along each path. Averaging them out lets the first walk run freely through the second cutoff. Only times strictly after that cutoff contribute to the covariance.

**Covariance for two starting sites** · Quentin Berger, Francesco Caravenna, Jeremy Clark, Alexander Dunlap, Yu Gu, Ziyang Liu, Shuta Nakajima, Rongfeng Sun, Li-Cheng Tsai, Zuodi Xie, Nikos Zygouras · [The Critical 2D KPZ Process](https://arxiv.org/pdf/2610.31614v1) · Preprint · publication unconfirmed as of 2026-12-27 · [arXiv 2610.31614v1](https://arxiv.org/pdf/2610.31614v1)

(1.3), p. 3, (2.5), p. 10, and the display before (4.2) and (4.2), p. 19

The terminal arrival carries a weight. The authors first take two deterministic starting distributions and then give the covariance for two sites with a common cutoff. Lemma 7.6 estimates a single-site second moment separately.

**Variance of the spatial average** · Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [On the Moments of the (2+1)-Dimensional Directed Polymer and Stochastic Heat Equation in the Critical Window](https://doi.org/10.1007/s00220-019-03527-z) · [Communications in Mathematical Physics 372(2) (2019), 385–440](https://doi.org/10.1007/s00220-019-03527-z) · Published text · [arXiv 1808.03586v2](https://arxiv.org/pdf/1808.03586v2)

Published version · (2.1), (2.6) and (2.8), p. 398, (2.12), p. 399, and (3.2)–(3.3), p. 402 · arXiv 1808.03586v2 · (2.1) and (2.6), p. 12, (2.8) and (2.12), p. 13, and (3.2)–(3.3), p. 16 · Both versions omit the terminal disorder layer. The library includes the last arrival. Compare the last weighted times before identifying the sums.

The variance uses one starting profile twice. The terminal disorder layer is omitted. In comparing the sums, match the last weighted time in each model. For the mixed second moment add the product of the two means to the covariance.

**Source status** · At least one cited work is available here as a preprint with publication status unconfirmed.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Berger and coauthors · Caravenna, Sun and Zygouras**. Transition averaging and spatial variance. Berger and coauthors, arXiv 2610.31614v1, (1.3), p. 3, (2.5), p. 10, and (4.2), p. 19 · Caravenna, Sun and Zygouras, (2.1), (2.6) and (2.8), p. 398, and (3.2)–(3.3), p. 402. Comparison from the recorded source review. Caravenna, Sun and Zygouras compute a variance with the same starting profile twice and omit the terminal disorder layer. Berger and coauthors already allow two starting sites at a common cutoff and include that layer. The library permits unequal cutoffs, general lattice increments and a general admissible disorder law.

- Quentin Berger, Francesco Caravenna, Jeremy Clark, Alexander Dunlap, Yu Gu, Ziyang Liu, Shuta Nakajima, Rongfeng Sun, Li-Cheng Tsai, Zuodi Xie, Nikos Zygouras · [The Critical 2D KPZ Process](https://arxiv.org/pdf/2610.31614v1) · Preprint · publication unconfirmed as of 2026-12-26 · [arXiv 2610.31614v1](https://arxiv.org/pdf/2610.31614v1) · [Passage](https://arxiv.org/pdf/2610.31614v1#page=19)

- Francesco Caravenna, Rongfeng Sun, Nikos Zygouras · [On the Moments of the (2+1)-Dimensional Directed Polymer and Stochastic Heat Equation in the Critical Window](https://doi.org/10.1007/s00220-019-03527-z) · [Communications in Mathematical Physics 372(2) (2019), 385–440](https://doi.org/10.1007/s00220-019-03527-z) · [arXiv 1808.03586v2](https://arxiv.org/pdf/1808.03586v2) · [Passage](https://doi.org/10.1007/s00220-019-03527-z)

## Proof idea

Average over the reference walk positions at the cutoffs. Only times after both cutoffs can contribute a common disorder weight. Expand the product of collision factors and group the nonconstant terms by the earliest selected time. The walks must meet then but may also have met earlier. This gives the ordinary meeting probability from the original sites times the variance of one normalized weight and the second moment for the time left. When the sum is finite, subtract the product of the two unit means to obtain the covariance.

## Lean implementation

The local proof uses retained spatial identities and the earlier specialized proof precedents credited to Scott Armstrong.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/mixed.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.normalizedPointToPlane_transition_averaged_mixed_second_moment_and_covariance.json)
