# Theorem 15.18 · Vanishing mean maximal overlap on macroscopic intervals at zero normalized free energy for Gaussian disorder of positive variance and β ≠ 0

[Numbered index](../numbers.html#n15.18) · [DP, Theorem 15.18]

Reader’s guide · Site weights, Gaussian disorder and concentration · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.OverlapAndLayerRemoval.A3
#check DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian
```

[Dependency map](../maps/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian.html) · [Text](../maps/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian.md) · [Data](../maps/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian.json)

## Mathematical statement

**Assumptions**

Use a fixed walk and start. For the limiting overlap deductions assume v > 0 and β ≠ 0 as specified.

For a fixed step law, starting site and Gaussian disorder law of variance v > 0, suppose the limiting normalized free energy is zero at a fixed β ≠ 0. Fix 0 < δ ≤ 1. For each environment maximize the mean of R_(N,k) over intervals of at least δN times in 1,…,N. The expectation of this maximum tends to zero as N tends to infinity.

## Comparison with the literature

**Deduction**

Apply the tangent inequality before subtracting the annealed term. The resulting quadratic bound gives the vanishing overlap conclusions at zero normalized free energy under the stated nondegeneracy conditions.

[Compare by topic](../comparisons.html#n15.18)

## Setting and notation

- The independent site variables have a common Gaussian distribution. The parameter v is its variance.
- For two independent paths under the polymer law in the same environment, R_(N,k) is the probability of a meeting at time k with terminal time N. It is the sum of squared visit probabilities. R_N is its average over times 1 through N.
- F is the normalized free energy. A subscript indicates the finite horizon. The outer expectation averages over disorder.

## Scope

- The free energy is normalized by the annealed partition function. The overlap in the formulas is averaged over disorder.
- The fraction specifying the minimum interval length stays fixed while the duration increases.
- The averaging and interval conclusions are deductions from the preceding bounds.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.OverlapAndLayerRemoval.A3

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.OverlapAndLayerRemoval.A3
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem tendsto_expected_max_interval_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (μ : ℝ) (v : ℝ≥0)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P (gaussianReal μ v))
  (x : LatticeSite d) (hv : 0 < v) (β : ℝ) (hβ : β ≠ 0)
  (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1),
  let ν := gaussianReal μ v
  let hAbs : Integrable (fun r : ℝ => |r|) ν :=
    ((memLp_id_gaussianReal (μ := μ) (v := v) 1).integrable (by simp)).abs
  let M : ℕ+ → Ω → ℝ := fun N η =>
    let w := gibbsFactor β (fun j => ω j η)
    if h : pointToPlanePartitionFunction p w 0 N (Nat.zero_le _) x ≠ ∞ then
      ⨆ I : {ab : ℕ × ℕ // 1 ≤ ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 ≤ N ∧
            δ * (N : ℝ) ≤ ((Finset.Icc ab.1 ab.2).card : ℝ)},
        expectedIntervalOverlap p w 0 N (Nat.zero_le _) x h
          I.val.1 I.val.2 (Nat.zero_le _) I.property.2.1 I.property.2.2.1
    else 0
  normalizedFreeEnergy p ν β (integrable_exp_mul_gaussianReal β) hAbs = 0 →
  (∀ᵐ η ∂P, ∀ N : ℕ+,
    pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η))
      0 N (Nat.zero_le _) x ≠ ∞) ∧
  (∀ N : ℕ+, Integrable (M N) P) ∧
  Tendsto (fun N : ℕ+ => ∫ η, M N η ∂P) atTop (𝓝 0)
)
```

## Related results

- [Theorem 15.14 · Normalized finite-volume free energy as an overlap integral for Gaussian disorder](../results/DirectedPolymer.neg_normalizedFiniteFreeEnergy_eq_integral_overlap_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.15 · Limiting mean overlap for Gaussian disorder when the normalized free energy is differentiable](../results/DirectedPolymer.tendsto_expected_full_path_overlap_of_differentiable_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.16 · Quadratic lower bound on −F_N in terms of mean overlap for Gaussian disorder](../results/DirectedPolymer.expected_full_path_overlap_sq_le_neg_normalizedFiniteFreeEnergy_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.17 · Vanishing mean overlap at zero normalized free energy for Gaussian disorder of positive variance and β ≠ 0](../results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.1 · Real moments of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_real_moment.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.2 · Derivative of normalized finite-volume free energy in Gaussian disorder](../results/DirectedPolymer.hasDerivAt_normalizedFiniteFreeEnergy_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.3 · Explicit exponential moment bound for the centered log partition function](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le_explicit.md) · Site weights, Gaussian disorder and concentration

## Cite this result

[DP, Theorem 15.18] · `\cite[Theorem~15.18]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 15.18 in the bibliography](../bibliography.html?q=15.18)

- [Philippe Carmona, Yueyun Hu · Lemma 7.1 and proof, pp. 454–455 (CH02)](../bibliography.html#CH02-sf)
- [Path Overlap submission · Equations (1.11) and (1.13), pp. 3 and 5 (MS)](../bibliography.html#ms-ref-13-22)

Starting from the finite-volume derivative identity for Gaussian disorder, evaluate the tangent to the unnormalized free energy at the original parameter times one minus the mean overlap. The quadratic bound is a deduction. For positive variance and nonzero parameter it implies vanishing mean overlap at zero limiting free energy. A fixed lower bound on relative interval length transfers this estimate.

**Comparison** · Philippe Carmona, Yueyun Hu · [On the partition function of a directed polymer in a Gaussian random environment](https://doi.org/10.1007/s004400200213) · [Probability Theory and Related Fields 124(3) (2002), 431–457](https://doi.org/10.1007/s004400200213) · [Article text](https://link.springer.com/content/pdf/10.1007/s004400200213.pdf)

§7, Lemma 7.1 and proof, pp. 454–455, especially (7.1)

Fix a positive duration. For standard Gaussian disorder and β > 0, let r be the expected full-path overlap. Lemma 7.1 gives β(1 − r) for the derivative of the unnormalized free energy per step. The section is titled “Integration by parts”. Carmona and Hu use a Brownian representation, Itô’s formula and quadratic variation. They credit Comets and Neveu for the idea of using Itô’s formula. The finite-volume derivative identity is the point of comparison. Further arguments are needed for the present result.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Zi'an Li, Rongfeng Sun, Ran Wei and Hang Zhang · Carmona and Hu**. Derivative identity for Gaussian disorder and the finite-volume tangent bound. Li, Sun, Wei and Zhang, submission copy, Equations (1.11) and (1.13), pp. 3 and 5 · Carmona and Hu (2002), §7, Lemma 7.1 and proof, pp. 454–455, especially (7.1). Joint manuscript comparison and direct deductions. The manuscript supplies the overlap convention. Carmona and Hu, Lemma 7.1, give the derivative identity for standard Gaussian disorder, positive inverse temperature and simple symmetric walk. The library uses convexity of the unnormalized free energy to obtain the tangent bound and deduces the limiting statements.

[Source correspondence for Li, Sun, Wei and Zhang](https://github.com/DirectedPolymerLEAN/Full-Path-Overlap-Lean/blob/bb41dbbb1671d633566e24dde70b240b85026c6a/docs/PAPER.md) · Li, Sun, Wei and Zhang, submission copy, Equations (1.11) and (1.13), pp. 3 and 5. The library uses the Gaussian bound from Theorem 15.17. For a fixed positive lower bound on relative interval length it first takes the maximum over intervals, then the disorder expectation.

- Philippe Carmona, Yueyun Hu · [On the partition function of a directed polymer in a Gaussian random environment](https://doi.org/10.1007/s004400200213) · [Probability Theory and Related Fields 124(3) (2002), 431–457](https://doi.org/10.1007/s004400200213) · [Article text](https://link.springer.com/content/pdf/10.1007/s004400200213.pdf) · [Passage](https://link.springer.com/article/10.1007/s004400200213)

## Proof idea

For each environment the sum of the overlaps on any eligible interval is at most the full sum. Dividing by the shortest allowed length bounds the maximum interval average by the full average divided by the fixed minimum length fraction. Take expectations and apply the vanishing mean overlap result for Gaussian disorder.

## Lean implementation

The library and the Path Overlap companion share the layer and reweighting calculations. The library covers countable probability vectors.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/weights.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian.json)
