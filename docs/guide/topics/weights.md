# Site weights, Gaussian disorder and concentration

Start from the law at a single site. The free energy formulas for Gaussian disorder and the concentration bounds for general disorder use different hypotheses.

[Compare with the literature](../comparisons.html#topic-15) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Read in a browser](weights.html)

## Changing the inverse temperature

[Theorem 15.1 · Real moments of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_real_moment.md) · [JSON](../results/DirectedPolymer.normalizedDisorderWeight_real_moment.json)

```lean
import DirectedPolymer.Frozen.DisorderMoments.M13_1
#check DirectedPolymer.normalizedDisorderWeight_real_moment
```

[Theorem 15.4 · Mixed centered moments at different inverse temperatures](../results/DirectedPolymer.normalizedDisorderWeight_mixed_centered_moment.md) · [JSON](../results/DirectedPolymer.normalizedDisorderWeight_mixed_centered_moment.json)

```lean
import DirectedPolymer.Frozen.DisorderMoments.M13_2
#check DirectedPolymer.normalizedDisorderWeight_mixed_centered_moment
```

[Theorem 15.5 · Right derivative of the normalized weight at zero](../results/DirectedPolymer.normalizedDisorderWeight_sub_one_tendsto_Lp.md) · [JSON](../results/DirectedPolymer.normalizedDisorderWeight_sub_one_tendsto_Lp.json)

```lean
import DirectedPolymer.Frozen.DisorderMoments.M13_3
#check DirectedPolymer.normalizedDisorderWeight_sub_one_tendsto_Lp
```

[Theorem 15.6 · Site weight variance as inverse temperature tends to zero](../results/DirectedPolymer.normalizedDisorderWeightVariance_tendsto_div_sq.md) · [JSON](../results/DirectedPolymer.normalizedDisorderWeightVariance_tendsto_div_sq.json)

```lean
import DirectedPolymer.Frozen.DisorderMoments.M13_4
#check DirectedPolymer.normalizedDisorderWeightVariance_tendsto_div_sq
```

## Convex functions of Gaussian variables

[Definition 15.7 · Real probability laws of Ehrhard type](../results/Critical2DKPZ.IsEhrhardType.md) · [JSON](../results/Critical2DKPZ.IsEhrhardType.json)

```lean
import DirectedPolymer.GaussianConvexity.Critical2DKPZ.Definitions.IsEhrhardType
#check Critical2DKPZ.IsEhrhardType
```

[Theorem 15.8 · Laws of convex functions of Gaussian vectors](../results/DirectedPolymer.isEhrhardType_map_of_convex_gaussian.md) · [JSON](../results/DirectedPolymer.isEhrhardType_map_of_convex_gaussian.json)

```lean
import DirectedPolymer.Frozen.GaussianConvexity.G1
#check DirectedPolymer.isEhrhardType_map_of_convex_gaussian
```

[Theorem 15.9 · Gaussian representation of laws of Ehrhard type](../results/DirectedPolymer.isEhrhardType_iff_exists_monotone_convex.md) · [JSON](../results/DirectedPolymer.isEhrhardType_iff_exists_monotone_convex.json)

```lean
import DirectedPolymer.Frozen.GaussianConvexity.G2
#check DirectedPolymer.isEhrhardType_iff_exists_monotone_convex
```

[Theorem 15.10 · Weak limits of laws of Ehrhard type](../results/DirectedPolymer.isEhrhardType_of_tendsto.md) · [JSON](../results/DirectedPolymer.isEhrhardType_of_tendsto.json)

```lean
import DirectedPolymer.Frozen.GaussianConvexity.G3
#check DirectedPolymer.isEhrhardType_of_tendsto
```

[Theorem 15.11 · Negative exponential moments of laws of Ehrhard type](../results/DirectedPolymer.integrable_exp_mul_of_isEhrhardType.md) · [JSON](../results/DirectedPolymer.integrable_exp_mul_of_isEhrhardType.json)

```lean
import DirectedPolymer.Frozen.GaussianConvexity.G4
#check DirectedPolymer.integrable_exp_mul_of_isEhrhardType
```

[Theorem 15.12 · Moments of exponentially normalized laws of Ehrhard type](../results/DirectedPolymer.isEhrhardType_normalized_moment_bounds.md) · [JSON](../results/DirectedPolymer.isEhrhardType_normalized_moment_bounds.json)

```lean
import DirectedPolymer.Frozen.GaussianConvexity.M1
#check DirectedPolymer.isEhrhardType_normalized_moment_bounds
```

[Theorem 15.13 · Moment bounds for partition functions averaged over starting sites in Gaussian disorder](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian.json)

```lean
import DirectedPolymer.Frozen.GaussianPartitionFunction.P3
#check DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian
```

## Free energy and overlap for Gaussian disorder

[Theorem 15.2 · Derivative of normalized finite-volume free energy in Gaussian disorder](../results/DirectedPolymer.hasDerivAt_normalizedFiniteFreeEnergy_gaussian.md) · [JSON](../results/DirectedPolymer.hasDerivAt_normalizedFiniteFreeEnergy_gaussian.json)

```lean
import DirectedPolymer.Frozen.GaussianFreeEnergyOverlap.B
#check DirectedPolymer.hasDerivAt_normalizedFiniteFreeEnergy_gaussian
```

[Theorem 15.14 · Normalized finite-volume free energy as an overlap integral for Gaussian disorder](../results/DirectedPolymer.neg_normalizedFiniteFreeEnergy_eq_integral_overlap_gaussian.md) · [JSON](../results/DirectedPolymer.neg_normalizedFiniteFreeEnergy_eq_integral_overlap_gaussian.json)

```lean
import DirectedPolymer.Frozen.GaussianFreeEnergyOverlap.C
#check DirectedPolymer.neg_normalizedFiniteFreeEnergy_eq_integral_overlap_gaussian
```

[Theorem 15.15 · Limiting mean overlap for Gaussian disorder when the normalized free energy is differentiable](../results/DirectedPolymer.tendsto_expected_full_path_overlap_of_differentiable_gaussian.md) · [JSON](../results/DirectedPolymer.tendsto_expected_full_path_overlap_of_differentiable_gaussian.json)

```lean
import DirectedPolymer.Frozen.GaussianFreeEnergyOverlap.D
#check DirectedPolymer.tendsto_expected_full_path_overlap_of_differentiable_gaussian
```

[Theorem 15.16 · Quadratic lower bound on −F_N in terms of mean overlap for Gaussian disorder](../results/DirectedPolymer.expected_full_path_overlap_sq_le_neg_normalizedFiniteFreeEnergy_gaussian.md) · [JSON](../results/DirectedPolymer.expected_full_path_overlap_sq_le_neg_normalizedFiniteFreeEnergy_gaussian.json)

```lean
import DirectedPolymer.Frozen.OverlapAndLayerRemoval.A1
#check DirectedPolymer.expected_full_path_overlap_sq_le_neg_normalizedFiniteFreeEnergy_gaussian
```

[Theorem 15.17 · Vanishing mean overlap at zero normalized free energy for Gaussian disorder of positive variance and β ≠ 0](../results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian.md) · [JSON](../results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian.json)

```lean
import DirectedPolymer.Frozen.OverlapAndLayerRemoval.A2
#check DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian
```

[Theorem 15.18 · Vanishing mean maximal overlap on macroscopic intervals at zero normalized free energy for Gaussian disorder of positive variance and β ≠ 0](../results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian.md) · [JSON](../results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian.json)

```lean
import DirectedPolymer.Frozen.OverlapAndLayerRemoval.A3
#check DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian
```

## Fluctuations of the logarithm

[Theorem 15.3 · Explicit exponential moment bound for the centered log partition function](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le_explicit.md) · [JSON](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le_explicit.json)

```lean
import DirectedPolymer.Frozen.LogPartitionFunctionConcentration.C1
#check DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le_explicit
```

[Theorem 15.19 · Explicit tail estimates for the centered log partition function](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_tail_le_explicit.md) · [JSON](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_tail_le_explicit.json)

```lean
import DirectedPolymer.Frozen.LogPartitionFunctionConcentration.C2
#check DirectedPolymer.log_pointToPlanePartitionFunction_centered_tail_le_explicit
```

[Theorem 15.20 · Explicit bound on the expected maximum of absolute centered log partition functions](../results/DirectedPolymer.integral_max_abs_centered_log_pointToPlanePartitionFunction_le_explicit.md) · [JSON](../results/DirectedPolymer.integral_max_abs_centered_log_pointToPlanePartitionFunction_le_explicit.json)

```lean
import DirectedPolymer.Frozen.LogPartitionFunctionConcentration.C3
#check DirectedPolymer.integral_max_abs_centered_log_pointToPlanePartitionFunction_le_explicit
```

## Related results from other topics

Each entry keeps its original number. Follow a title to read the assumptions and the full statement.

### Site weights, normalization and variance

- [Definition 1.14 · Gibbs weight at a single site](../results/DirectedPolymer.gibbsFactor.md) · Paths and partition functions
- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · Paths and partition functions
- [Definition 1.54 · Field of normalized site weights](../results/DirectedPolymer.normalizedGibbsFactor.md) · Paths and partition functions
- [Theorem 1.58 · Mean of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_mean_one.md) · Paths and partition functions
- [Definition 4.7 · Variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeightVariance.md) · Second moments and convergence
- [Theorem 4.9 · Finiteness of the variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance.md) · Second moments and convergence
- [Theorem 5.40 · Monotonicity of the variance of a normalized weight](../results/DirectedPolymer.normalizedDisorderWeightVariance_mono_and_strictMono_of_finite.md) · Free energy and critical points
- [Theorem 18.22 · Independence and moments of centered site weights](../results/DirectedPolymer.normalizedDisorderWeight_sub_one_independent_moments.md) · Polynomial chaos and the polymer expansion

### Derivatives and concentration of the log partition function

- [Theorem 1.27 · Single-site derivative of the log partition function](../results/DirectedPolymer.hasDerivAt_log_partitionFunction_update_site.md) · Paths and partition functions
- [Theorem 1.29 · Squared derivatives of the log partition function and visit probabilities](../results/DirectedPolymer.sum_sq_deriv_log_partitionFunction_eq_sum_sq_visit.md) · Paths and partition functions
- [Theorem 1.30 · Squared derivatives of the log partition function and expected interval overlap](../results/DirectedPolymer.sum_sq_deriv_log_pointToPlane_eq_expectedIntervalOverlap.md) · Paths and partition functions
- [Theorem 4.23 · Centered log partition function under normalization](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_eq_normalized.md) · Second moments and convergence
- [Theorem 4.24 · Exponential moment bound near zero for the centered log partition function](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le.md) · Second moments and convergence
- [Theorem 4.25 · Two-sided deviations of the log partition function](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_tail_le.md) · Second moments and convergence
- [Theorem 4.26 · Expected maximum of absolute centered log partition functions](../results/DirectedPolymer.integral_max_abs_centered_log_pointToPlanePartitionFunction_le.md) · Second moments and convergence

### Exponential moments and Gaussian disorder

- [Definition 8.1 · Ratio of the log moment generating function to its argument](../results/Critical2DKPZ.logMGFRatio.md) · Gaussian disorder and logarithms
- [Theorem 13.20 · Exponential collision and overlap bounds for Gaussian disorder](../results/DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian.md) · Spatial covariance and meetings of two paths

### Further reading

- [Theorem 13.3 · Expected full-path overlap of order 1/N for a polymer of length N](../results/DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds.md) · Spatial covariance and meetings of two paths
- [Theorem 14.12 · Overlap after reweighting a countable probability vector](../results/DirectedPolymer.expected_overlap_after_reweighting_ge.md) · Delocalization and removal of a layer
- [Theorem 14.3 · Average endpoint overlap criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap.md) · Delocalization and removal of a layer
