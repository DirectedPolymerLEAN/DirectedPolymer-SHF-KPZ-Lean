# Theorem 15.14 · Normalized finite-volume free energy as an overlap integral for Gaussian disorder

[Numbered index](../numbers.html#n15.14) · [DP, Theorem 15.14]

Reader’s guide · Site weights, Gaussian disorder and concentration · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.GaussianFreeEnergyOverlap.C
#check DirectedPolymer.neg_normalizedFiniteFreeEnergy_eq_integral_overlap_gaussian
```

[Dependency map](../maps/DirectedPolymer.neg_normalizedFiniteFreeEnergy_eq_integral_overlap_gaussian.html) · [Text](../maps/DirectedPolymer.neg_normalizedFiniteFreeEnergy_eq_integral_overlap_gaussian.md) · [Data](../maps/DirectedPolymer.neg_normalizedFiniteFreeEnergy_eq_integral_overlap_gaussian.json)

## Mathematical statement

**Assumptions**

Fix the walk and starting site. The Gaussian disorder may have zero variance. The inverse temperature may be any real number.

For Gaussian disorder of variance v ≥ 0 and fixed N ≥ 1, the negative of the normalized finite-volume free energy at β is the integral from 0 to β of vt times the mean full-path overlap at inverse temperature t. The formula uses the oriented integral when β < 0.

## Comparison with the literature

**Different setting**

The derivative formula accounts for the Gaussian variance and the subtracted annealed term. Integration from zero gives the corresponding formula for the free energy.

[Compare by topic](../comparisons.html#n15.14)

## Setting and notation

- The independent site variables have a common Gaussian distribution. The parameter v is its variance.
- For two independent paths under the polymer law in the same environment, R_(N,k) is the probability of a meeting at time k with terminal time N. It is the sum of squared visit probabilities. R_N is its average over times 1 through N.
- F is the normalized free energy. A subscript indicates the finite horizon. The outer expectation averages over disorder.

## Scope

- The free energy is normalized by the annealed partition function. The overlap in the formulas is averaged over disorder.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.GaussianFreeEnergyOverlap.C

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.GaussianFreeEnergyOverlap.C
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem neg_normalizedFiniteFreeEnergy_eq_integral_overlap_gaussian : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (μ : ℝ) (v : ℝ≥0)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P (gaussianReal μ v))
  (x : LatticeSite d) (N : ℕ+),
  let ν := gaussianReal μ v
  let hAbs : Integrable (fun r : ℝ => |r|) ν :=
    ((memLp_id_gaussianReal (μ := μ) (v := v) 1).integrable (by simp)).abs
  let F : ℝ → ℝ := fun β => normalizedFiniteFreeEnergy p ν β
    (integrable_exp_mul_gaussianReal β) hAbs P ω hLaw hIndep x N
  let R : ℝ → Ω → ℝ := fun β η =>
    let w := gibbsFactor β (fun j => ω j η)
    if h : pointToPlanePartitionFunction p w 0 N (Nat.zero_le _) x ≠ ∞ then
      expectedIntervalOverlap p w 0 N (Nat.zero_le _) x h
        1 N (Nat.zero_le _) N.property le_rfl
    else 0
  (∀ᵐ η ∂P, ∀ β : ℝ,
    pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η))
      0 N (Nat.zero_le _) x ≠ ∞) ∧
  (∀ β : ℝ, Integrable (R β) P) ∧
  let g : ℝ → ℝ := fun t => (v : ℝ) * t * (∫ η, R t η ∂P)
  ∀ β : ℝ, IntervalIntegrable g volume 0 β ∧
    -F β = ∫ t in (0 : ℝ)..β, g t
)
```

## Related results

- [Theorem 15.15 · Limiting mean overlap for Gaussian disorder when the normalized free energy is differentiable](../results/DirectedPolymer.tendsto_expected_full_path_overlap_of_differentiable_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.16 · Quadratic lower bound on −F_N in terms of mean overlap for Gaussian disorder](../results/DirectedPolymer.expected_full_path_overlap_sq_le_neg_normalizedFiniteFreeEnergy_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.17 · Vanishing mean overlap at zero normalized free energy for Gaussian disorder of positive variance and β ≠ 0](../results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.18 · Vanishing mean maximal overlap on macroscopic intervals at zero normalized free energy for Gaussian disorder of positive variance and β ≠ 0](../results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.2 · Derivative of normalized finite-volume free energy in Gaussian disorder](../results/DirectedPolymer.hasDerivAt_normalizedFiniteFreeEnergy_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Definition 5.13 · Expected overlap on a time interval](../results/DirectedPolymer.expectedIntervalOverlap.md) · Free energy and critical points
- [Theorem 15.1 · Real moments of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_real_moment.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.3 · Explicit exponential moment bound for the centered log partition function](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le_explicit.md) · Site weights, Gaussian disorder and concentration

## Cite this result

[DP, Theorem 15.14] · `\cite[Theorem~15.14]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 15.14 in the bibliography](../bibliography.html?q=15.14)

- [Erik Bates, Sourav Chatterjee · Corollary 3.10, (3.13), p. 2772, proof pp. 2772–2773 (BC20)](../bibliography.html#BC20-sa)
- [Philippe Carmona, Yueyun Hu · Lemma 7.1 and proof, pp. 454–455 (CH02)](../bibliography.html#CH02-sf)

Carmona and Hu give the finite-volume derivative calculation for Gaussian disorder. Account for the variance of the Gaussian disorder and subtraction of the annealed term. Convergence of the mean overlap uses differentiability of the limit at the specified nonzero parameter.

**Comparison** · Philippe Carmona, Yueyun Hu · [On the partition function of a directed polymer in a Gaussian random environment](https://doi.org/10.1007/s004400200213) · [Probability Theory and Related Fields 124(3) (2002), 431–457](https://doi.org/10.1007/s004400200213) · [Article text](https://link.springer.com/content/pdf/10.1007/s004400200213.pdf)

§7, Lemma 7.1 and proof, pp. 454–455, especially (7.1)

Fix a positive duration. For standard Gaussian disorder and β > 0, let r be the expected full-path overlap. Lemma 7.1 gives β(1 − r) for the derivative of the unnormalized free energy per step. The section is titled “Integration by parts”. Carmona and Hu use a Brownian representation, Itô’s formula and quadratic variation. They credit Comets and Neveu for the idea of using Itô’s formula. The finite-volume derivative identity is the point of comparison. Further arguments are needed for the present result.

**Comparison** · Erik Bates, Sourav Chatterjee · [Localization in Gaussian disordered systems at low temperature](https://doi.org/10.1214/20-aop1436) · [The Annals of Probability 48(6) (2020), 2755–2806](https://doi.org/10.1214/20-aop1436) · [Article text](https://par.nsf.gov/servlets/purl/10223283#page=18) · [arXiv 1906.05502v4](https://arxiv.org/pdf/1906.05502v4)

Published version · Corollary 3.10, (3.13), p. 2772, proof pp. 2772–2773 · arXiv 1906.05502v4 · Corollary 3.10, (3.17), p. 24 · The derivative formula moved from (3.17) to (3.13). The published (3.17) concerns fluctuations.

This is a limiting identity. For the finite derivative compare Carmona and Hu. Integrating that derivative is a further step.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Carmona and Hu · Bates and Chatterjee**. Free energy and overlap for Gaussian disorder. Carmona and Hu (2002), §7, Lemma 7.1 and proof, pp. 454–455, especially (7.1) · Bates and Chatterjee, journal, Corollary 3.10, (3.13), p. 2772. Comparison of derivative identities for Gaussian disorder. Carmona and Hu keep the terminal time fixed and count meetings at all positive times through that horizon. For simple symmetric walk, standard Gaussian disorder and positive inverse temperature, subtract the derivative of the annealed term from their formula to obtain the normalized derivative. The more general model, integration and the limit at differentiability points require further arguments.

- Philippe Carmona, Yueyun Hu · [On the partition function of a directed polymer in a Gaussian random environment](https://doi.org/10.1007/s004400200213) · [Probability Theory and Related Fields 124(3) (2002), 431–457](https://doi.org/10.1007/s004400200213) · [Article text](https://link.springer.com/content/pdf/10.1007/s004400200213.pdf) · [Passage](https://link.springer.com/article/10.1007/s004400200213)

- Erik Bates, Sourav Chatterjee · [Localization in Gaussian disordered systems at low temperature](https://doi.org/10.1214/20-aop1436) · [The Annals of Probability 48(6) (2020), 2755–2806](https://doi.org/10.1214/20-aop1436) · [arXiv 1906.05502v4](https://arxiv.org/pdf/1906.05502v4) · [Article text](https://par.nsf.gov/servlets/purl/10223283) · [Passage](https://par.nsf.gov/servlets/purl/10223283#page=18)

## Proof idea

Integrate the finite-volume derivative identity, using continuity of the mean overlap and the value zero of the normalized free energy at zero. The oriented integral also covers negative inverse temperatures.

## Lean implementation

The library uses Gaussian smoothing and convexity arguments from Scott Armstrong’s Critical2DKPZ as well as local overlap identities.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/weights.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.neg_normalizedFiniteFreeEnergy_eq_integral_overlap_gaussian.json)
