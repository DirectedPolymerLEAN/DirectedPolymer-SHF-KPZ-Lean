# Theorem 15.15 · Limiting mean overlap for Gaussian disorder when the normalized free energy is differentiable

[Numbered index](../numbers.html#n15.15) · [DP, Theorem 15.15]

Reader’s guide · Site weights, Gaussian disorder and concentration · theorem · Source checks of 25 December 2026

```lean
import DirectedPolymer.Frozen.GaussianFreeEnergyOverlap.D
#check DirectedPolymer.tendsto_expected_full_path_overlap_of_differentiable_gaussian
```

[Dependency map](../maps/DirectedPolymer.tendsto_expected_full_path_overlap_of_differentiable_gaussian.html) · [Text](../maps/DirectedPolymer.tendsto_expected_full_path_overlap_of_differentiable_gaussian.md) · [Data](../maps/DirectedPolymer.tendsto_expected_full_path_overlap_of_differentiable_gaussian.json)

## Mathematical statement

**Assumptions**

Use a fixed walk and start. For the limiting overlap deductions assume v > 0 and β ≠ 0 as specified.

Fix the walk, starting site, Gaussian law of variance v > 0 and β ≠ 0. If the normalized free energy F is differentiable at β, the mean full-path overlap converges to −F′(β)/(vβ) as N tends to infinity.

## Comparison with the literature

**Corresponding formulation · Manuscript comparison**

The limiting derivative comparison uses differentiability at the specified nonzero parameter and accounts for the Gaussian variance and the annealed term.

**Outstanding reference question**

- Check the numbering and pages against the posted arXiv version when it appears.

[Compare by topic](../comparisons.html#n15.15)

## Setting and notation

- The independent site variables have a common Gaussian distribution. The parameter v is its variance.
- For two independent paths under the polymer law in the same environment, R_(N,k) is the probability of a meeting at time k with terminal time N. It is the sum of squared visit probabilities. R_N is its average over times 1 through N.
- F is the normalized free energy. A subscript indicates the finite horizon. The outer expectation averages over disorder.

## Scope

- The free energy is normalized by the annealed partition function. The overlap in the formulas is averaged over disorder.

## Import paths

Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

Defining module — DirectedPolymer.Frozen.GaussianFreeEnergyOverlap.D

Documented imports. Choose one. Other routes may exist.

```lean
import DirectedPolymer.Frozen.GaussianFreeEnergyOverlap.D
```

## Exact Lean declaration

This excerpt uses the original namespace. Use the displayed import and lookup in your own project.

```lean
theorem tendsto_expected_full_path_overlap_of_differentiable_gaussian : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (μ : ℝ) (v : ℝ≥0)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P (gaussianReal μ v))
  (x : LatticeSite d) (hv : 0 < v) (β : ℝ) (hβ : β ≠ 0),
  let ν := gaussianReal μ v
  let hAbs : Integrable (fun r : ℝ => |r|) ν :=
    ((memLp_id_gaussianReal (μ := μ) (v := v) 1).integrable (by simp)).abs
  let F : ℝ → ℝ := fun t => normalizedFreeEnergy p ν t
    (integrable_exp_mul_gaussianReal t) hAbs
  let R : ℕ+ → Ω → ℝ := fun N η =>
    let w := gibbsFactor β (fun j => ω j η)
    if h : pointToPlanePartitionFunction p w 0 N (Nat.zero_le _) x ≠ ∞ then
      expectedIntervalOverlap p w 0 N (Nat.zero_le _) x h
        1 N (Nat.zero_le _) N.property le_rfl
    else 0
  DifferentiableAt ℝ F β →
  (∀ᵐ η ∂P, ∀ N : ℕ+,
    pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η))
      0 N (Nat.zero_le _) x ≠ ∞) ∧
  (∀ N : ℕ+, Integrable (R N) P) ∧
  Tendsto (fun N : ℕ+ => ∫ η, R N η ∂P) atTop
    (𝓝 (-deriv F β / ((v : ℝ) * β)))
)
```

## Related results

- [Theorem 15.14 · Normalized finite-volume free energy as an overlap integral for Gaussian disorder](../results/DirectedPolymer.neg_normalizedFiniteFreeEnergy_eq_integral_overlap_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.16 · Quadratic lower bound on −F_N in terms of mean overlap for Gaussian disorder](../results/DirectedPolymer.expected_full_path_overlap_sq_le_neg_normalizedFiniteFreeEnergy_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.17 · Vanishing mean overlap at zero normalized free energy for Gaussian disorder of positive variance and β ≠ 0](../results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.18 · Vanishing mean maximal overlap on macroscopic intervals at zero normalized free energy for Gaussian disorder of positive variance and β ≠ 0](../results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Definition 5.1 · Normalized limiting free energy](../results/DirectedPolymer.normalizedFreeEnergy.md) · Free energy and critical points
- [Theorem 15.1 · Real moments of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_real_moment.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.2 · Derivative of normalized finite-volume free energy in Gaussian disorder](../results/DirectedPolymer.hasDerivAt_normalizedFiniteFreeEnergy_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.3 · Explicit exponential moment bound for the centered log partition function](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le_explicit.md) · Site weights, Gaussian disorder and concentration

## Cite this result

[DP, Theorem 15.15] · `\cite[Theorem~15.15]{DirectedPolymer010}` · [Library BibTeX](../citations/library.bib)

Library version 0.1.0 · DOI 10.5281/zenodo.25719403. Cite the original mathematical sources for their contributions.

## Mathematical sources

[Find Theorem 15.15 in the bibliography](../bibliography.html?q=15.15)

- [Erik Bates, Sourav Chatterjee · Corollary 3.10, equation (3.13) (BC20)](../bibliography.html#BC20-r1)
- [Philippe Carmona, Yueyun Hu · Lemma 7.1 and proof, pp. 454–455 (CH02)](../bibliography.html#CH02-sf)
- [Path Overlap submission · Discussion after (1.11), p. 4, and after Lemma 3.2, p. 11 (MS)](../bibliography.html#ms-ref-15-15)

For the limiting identity compare Bates and Chatterjee. After accounting for the variance of the Gaussian disorder and the annealed term, differentiability of the limit at the specified nonzero parameter determines the limiting mean overlap.

Li, Sun, Wei and Zhang, submission copy, Discussion after (1.11), p. 4, and after Lemma 3.2, p. 11. The paper gives the identity at differentiability points for standard Gaussian disorder. The library treats arbitrary positive variance and nonzero real inverse temperature. The denominator includes the variance.

**Comparison** · Philippe Carmona, Yueyun Hu · [On the partition function of a directed polymer in a Gaussian random environment](https://doi.org/10.1007/s004400200213) · [Probability Theory and Related Fields 124(3) (2002), 431–457](https://doi.org/10.1007/s004400200213) · [Article text](https://link.springer.com/content/pdf/10.1007/s004400200213.pdf)

§7, Lemma 7.1 and proof, pp. 454–455, especially (7.1)

Fix a positive duration. For standard Gaussian disorder and β > 0, let r be the expected full-path overlap. Lemma 7.1 gives β(1 − r) for the derivative of the unnormalized free energy per step. The section is titled “Integration by parts”. Carmona and Hu use a Brownian representation, Itô’s formula and quadratic variation. They credit Comets and Neveu for the idea of using Itô’s formula. The finite-volume derivative identity is the point of comparison. Further arguments are needed for the present result.

**Comparison** · Erik Bates, Sourav Chatterjee · [Localization in Gaussian disordered systems at low temperature](https://doi.org/10.1214/20-aop1436) · [The Annals of Probability 48(6) (2020), 2755–2806](https://doi.org/10.1214/20-aop1436) · [Article text](https://par.nsf.gov/servlets/purl/10223283#page=18) · [arXiv 1906.05502v4](https://arxiv.org/pdf/1906.05502v4)

Published version · Corollary 3.10, (3.13), p. 2772, proof pp. 2772–2773 · arXiv 1906.05502v4 · Corollary 3.10, (3.17), p. 24 · The derivative formula moved from (3.17) to (3.13). The published (3.17) concerns fluctuations.

Bates and Chatterjee treat a centered Gaussian field of variance equal to the duration under assumptions (A1)–(A4). At a nonnegative inverse temperature where the limiting free energy is differentiable, its derivative equals the inverse temperature times one minus the limiting mean overlap. Compare after rescaling the variance and subtracting the annealed term. For a negative parameter use Gaussian symmetry.

**Source status** · The comparison uses the submission copy checked on 29 December 2026. Page numbers may change in the posted paper.

## Other comparisons for the topic

These references concern the topic. See the comparison above for this theorem.

**Carmona and Hu · Bates and Chatterjee**. Free energy and overlap for Gaussian disorder. Carmona and Hu (2002), §7, Lemma 7.1 and proof, pp. 454–455, especially (7.1) · Bates and Chatterjee, journal, Corollary 3.10, (3.13), p. 2772. Comparison of derivative identities for Gaussian disorder. Carmona and Hu keep the terminal time fixed and count meetings at all positive times through that horizon. For simple symmetric walk, standard Gaussian disorder and positive inverse temperature, subtract the derivative of the annealed term from their formula to obtain the normalized derivative. The more general model, integration and the limit at differentiability points require further arguments.

- Philippe Carmona, Yueyun Hu · [On the partition function of a directed polymer in a Gaussian random environment](https://doi.org/10.1007/s004400200213) · [Probability Theory and Related Fields 124(3) (2002), 431–457](https://doi.org/10.1007/s004400200213) · [Article text](https://link.springer.com/content/pdf/10.1007/s004400200213.pdf) · [Passage](https://link.springer.com/article/10.1007/s004400200213)

- Erik Bates, Sourav Chatterjee · [Localization in Gaussian disordered systems at low temperature](https://doi.org/10.1214/20-aop1436) · [The Annals of Probability 48(6) (2020), 2755–2806](https://doi.org/10.1214/20-aop1436) · [arXiv 1906.05502v4](https://arxiv.org/pdf/1906.05502v4) · [Article text](https://par.nsf.gov/servlets/purl/10223283) · [Passage](https://par.nsf.gov/servlets/purl/10223283#page=18)

## Proof idea

Add back the one-site log moment generating function to obtain convex functions. At a differentiability point of the limit, secant slopes on either side force convergence of the derivatives. Subtract the normalizing derivative and divide by the nonzero variance and inverse temperature in the overlap identity.

## Lean implementation

The library uses Gaussian smoothing and convexity arguments from Scott Armstrong’s Critical2DKPZ as well as local overlap identities.

Axioms reported for this declaration and its dependencies — Classical.choice, Quot.sound, propext.

Directed Polymer, SHF and KPZ · 0.1.0 · Lean 4.35.0 · Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every listed import for this name passed separately in module mode. All library names passed together in both module and ordinary files. The joint checks matched the registered type, any definition body and the axiom set.

[Topic index](../topics/weights.md) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Structured record](DirectedPolymer.tendsto_expected_full_path_overlap_of_differentiable_gaussian.json)
