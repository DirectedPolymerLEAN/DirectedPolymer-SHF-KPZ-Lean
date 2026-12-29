# Free energy and critical points

Find the two critical inverse temperatures, results on free energy and fixed-interval overlap identities.

[Compare with the literature](../comparisons.html#topic-5) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Read in a browser](free-energy.html)

## Independent exponential tilts

[Definition 5.4 · Density for a finite exponential tilt](../results/DirectedPolymer.finiteEnvironmentTiltDensity.md) · [JSON](../results/DirectedPolymer.finiteEnvironmentTiltDensity.json)

```lean
import DirectedPolymer.EnvironmentTilts
#check DirectedPolymer.finiteEnvironmentTiltDensity
```

[Theorem 5.5 · Mean of the product density for exponential tilting](../results/DirectedPolymer.integrable_finiteEnvironmentTiltDensity_and_integral_eq_one.md) · [JSON](../results/DirectedPolymer.integrable_finiteEnvironmentTiltDensity_and_integral_eq_one.json)

```lean
import DirectedPolymer.EnvironmentTilts
#check DirectedPolymer.integrable_finiteEnvironmentTiltDensity_and_integral_eq_one
```

[Theorem 5.6 · Probability measure under a finite exponential tilt](../results/DirectedPolymer.finite_environment_tilt_eq_withDensity_and_isProbabilityMeasure.md) · [JSON](../results/DirectedPolymer.finite_environment_tilt_eq_withDensity_and_isProbabilityMeasure.json)

```lean
import DirectedPolymer.EnvironmentTilts
#check DirectedPolymer.finite_environment_tilt_eq_withDensity_and_isProbabilityMeasure
```

[Theorem 5.7 · Independence and one-site laws after tilting](../results/DirectedPolymer.iIndepFun_and_identDistrib_finite_environment_tilt.md) · [JSON](../results/DirectedPolymer.iIndepFun_and_identDistrib_finite_environment_tilt.json)

```lean
import DirectedPolymer.EnvironmentTilts
#check DirectedPolymer.iIndepFun_and_identDistrib_finite_environment_tilt
```

[Theorem 5.8 · Moments of the product density for exponential tilting](../results/DirectedPolymer.integrable_finiteEnvironmentTiltDensity_rpow_and_integral_eq.md) · [JSON](../results/DirectedPolymer.integrable_finiteEnvironmentTiltDensity_rpow_and_integral_eq.json)

```lean
import DirectedPolymer.EnvironmentTilts
#check DirectedPolymer.integrable_finiteEnvironmentTiltDensity_rpow_and_integral_eq
```

[Theorem 5.9 · Exponential bound on the cost of small tilts](../results/DirectedPolymer.exists_uniform_finite_environment_tilt_cost_bound.md) · [JSON](../results/DirectedPolymer.exists_uniform_finite_environment_tilt_cost_bound.json)

```lean
import DirectedPolymer.EnvironmentTilts
#check DirectedPolymer.exists_uniform_finite_environment_tilt_cost_bound
```

[Theorem 5.10 · Bounding a fractional moment under the original law by a change of measure](../results/DirectedPolymer.integrable_rpow_and_integral_rpow_le_finite_environment_tilt.md) · [JSON](../results/DirectedPolymer.integrable_rpow_and_integral_rpow_le_finite_environment_tilt.json)

```lean
import DirectedPolymer.EnvironmentTilts
#check DirectedPolymer.integrable_rpow_and_integral_rpow_le_finite_environment_tilt
```

## Visits and interval overlap

[Definition 5.11 · Polymer visit probability](../results/DirectedPolymer.polymerVisitProbability.md) · [JSON](../results/DirectedPolymer.polymerVisitProbability.json)

```lean
import DirectedPolymer.FiniteVolume.Overlaps
#check DirectedPolymer.polymerVisitProbability
```

[Definition 5.12 · Overlap with a fixed path](../results/DirectedPolymer.conditionalOverlap.md) · [JSON](../results/DirectedPolymer.conditionalOverlap.json)

```lean
import DirectedPolymer.FiniteVolume.Overlaps
#check DirectedPolymer.conditionalOverlap
```

[Definition 5.13 · Expected overlap on a time interval](../results/DirectedPolymer.expectedIntervalOverlap.md) · [JSON](../results/DirectedPolymer.expectedIntervalOverlap.json)

```lean
import DirectedPolymer.FiniteVolume.Overlaps
#check DirectedPolymer.expectedIntervalOverlap
```

[Theorem 5.14 · Normalization of visit probabilities](../results/DirectedPolymer.polymerVisitProbability_normalization_and_bounds.md) · [JSON](../results/DirectedPolymer.polymerVisitProbability_normalization_and_bounds.json)

```lean
import DirectedPolymer.FiniteVolume.Overlaps
#check DirectedPolymer.polymerVisitProbability_normalization_and_bounds
```

[Theorem 5.15 · Visit probability from two partition functions](../results/DirectedPolymer.polymerVisitProbability_eq_partition_function_ratio.md) · [JSON](../results/DirectedPolymer.polymerVisitProbability_eq_partition_function_ratio.json)

```lean
import DirectedPolymer.FiniteVolume.Overlaps
#check DirectedPolymer.polymerVisitProbability_eq_partition_function_ratio
```

[Theorem 5.16 · Bounds on conditional and expected interval overlap](../results/DirectedPolymer.conditionalOverlap_and_expectedIntervalOverlap_bounds.md) · [JSON](../results/DirectedPolymer.conditionalOverlap_and_expectedIntervalOverlap_bounds.json)

```lean
import DirectedPolymer.FiniteVolume.Overlaps
#check DirectedPolymer.conditionalOverlap_and_expectedIntervalOverlap_bounds
```

[Theorem 5.17 · Conditional overlap as an expected fraction of meetings](../results/DirectedPolymer.conditionalOverlap_eq_polymer_expectation_of_path_overlap.md) · [JSON](../results/DirectedPolymer.conditionalOverlap_eq_polymer_expectation_of_path_overlap.json)

```lean
import DirectedPolymer.FiniteVolume.Overlaps
#check DirectedPolymer.conditionalOverlap_eq_polymer_expectation_of_path_overlap
```

[Theorem 5.18 · Averaging the conditional overlap](../results/DirectedPolymer.tsum_polymerMeasure_mul_conditionalOverlap_eq_expectedIntervalOverlap.md) · [JSON](../results/DirectedPolymer.tsum_polymerMeasure_mul_conditionalOverlap_eq_expectedIntervalOverlap.json)

```lean
import DirectedPolymer.FiniteVolume.Overlaps
#check DirectedPolymer.tsum_polymerMeasure_mul_conditionalOverlap_eq_expectedIntervalOverlap
```

[Theorem 5.19 · Interval overlap of two independent polymer paths](../results/DirectedPolymer.expectedIntervalOverlap_eq_two_independent_polymer_paths.md) · [JSON](../results/DirectedPolymer.expectedIntervalOverlap_eq_two_independent_polymer_paths.json)

```lean
import DirectedPolymer.FiniteVolume.Overlaps
#check DirectedPolymer.expectedIntervalOverlap_eq_two_independent_polymer_paths
```

## Expected logarithms at finite duration

[Definition 5.20 · Normalized finite-volume free energy](../results/DirectedPolymer.normalizedFiniteFreeEnergy.md) · [JSON](../results/DirectedPolymer.normalizedFiniteFreeEnergy.json)

```lean
import DirectedPolymer.FreeEnergy
#check DirectedPolymer.normalizedFiniteFreeEnergy
```

[Definition 5.21 · Sum of moments of normalized point-to-point partition functions over endpoints](../results/DirectedPolymer.normalizedPointToPointPartitionFunctionMomentSum.md) · [JSON](../results/DirectedPolymer.normalizedPointToPointPartitionFunctionMomentSum.json)

```lean
import DirectedPolymer.FreeEnergy
#check DirectedPolymer.normalizedPointToPointPartitionFunctionMomentSum
```

[Theorem 5.22 · Positivity and log integrability of the partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_pos_finite_and_integrable_log.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_pos_finite_and_integrable_log.json)

```lean
import DirectedPolymer.FreeEnergy
#check DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_pos_finite_and_integrable_log
```

[Theorem 5.23 · Bounds on normalized finite-volume free energy](../results/DirectedPolymer.normalizedFiniteFreeEnergy_bounds.md) · [JSON](../results/DirectedPolymer.normalizedFiniteFreeEnergy_bounds.json)

```lean
import DirectedPolymer.FreeEnergy
#check DirectedPolymer.normalizedFiniteFreeEnergy_bounds
```

[Theorem 5.24 · Superadditivity of the expected log partition function](../results/DirectedPolymer.expected_log_normalizedPointToPlanePartitionFunction_superadditive.md) · [JSON](../results/DirectedPolymer.expected_log_normalizedPointToPlanePartitionFunction_superadditive.json)

```lean
import DirectedPolymer.FreeEnergy
#check DirectedPolymer.expected_log_normalizedPointToPlanePartitionFunction_superadditive
```

[Theorem 5.25 · Common limit of the expected logarithm of Wₙ per step](../results/DirectedPolymer.exists_unique_normalized_free_energy_limit.md) · [JSON](../results/DirectedPolymer.exists_unique_normalized_free_energy_limit.json)

```lean
import DirectedPolymer.FreeEnergy
#check DirectedPolymer.exists_unique_normalized_free_energy_limit
```

## Log partition functions and moments of point-to-point partition functions

[Theorem 5.26 · Deterministic limit of the logarithm of Wₙ per step](../results/DirectedPolymer.exists_unique_normalized_free_energy_ae_L1_limit.md) · [JSON](../results/DirectedPolymer.exists_unique_normalized_free_energy_ae_L1_limit.json)

```lean
import DirectedPolymer.FreeEnergy
#check DirectedPolymer.exists_unique_normalized_free_energy_ae_L1_limit
```

[Theorem 5.27 · Negative normalized free energy from fractional moments of point-to-point partition functions](../results/DirectedPolymer.normalized_free_energy_neg_of_endpoint_fractional_moment_sum_lt_one.md) · [JSON](../results/DirectedPolymer.normalized_free_energy_neg_of_endpoint_fractional_moment_sum_lt_one.json)

```lean
import DirectedPolymer.FreeEnergy
#check DirectedPolymer.normalized_free_energy_neg_of_endpoint_fractional_moment_sum_lt_one
```

## Normalized limiting free energy

[Definition 5.1 · Normalized limiting free energy](../results/DirectedPolymer.normalizedFreeEnergy.md) · [JSON](../results/DirectedPolymer.normalizedFreeEnergy.json)

```lean
import DirectedPolymer.FreeEnergy.Limits
#check DirectedPolymer.normalizedFreeEnergy
```

[Theorem 5.28 · Limit, supremum and bounds for normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_characterization.md) · [JSON](../results/DirectedPolymer.normalizedFreeEnergy_characterization.json)

```lean
import DirectedPolymer.FreeEnergy.Limits
#check DirectedPolymer.normalizedFreeEnergy_characterization
```

[Theorem 5.29 · Finite-volume free energy independent of starting site and probability space](../results/DirectedPolymer.normalizedFiniteFreeEnergy_eq_of_iid_laws.md) · [JSON](../results/DirectedPolymer.normalizedFiniteFreeEnergy_eq_of_iid_laws.json)

```lean
import DirectedPolymer.FreeEnergy.Limits
#check DirectedPolymer.normalizedFiniteFreeEnergy_eq_of_iid_laws
```

[Theorem 5.30 · Almost sure and mean convergence to normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_ae_L1_limit.md) · [JSON](../results/DirectedPolymer.normalizedFreeEnergy_ae_L1_limit.json)

```lean
import DirectedPolymer.FreeEnergy.Limits
#check DirectedPolymer.normalizedFreeEnergy_ae_L1_limit
```

[Theorem 5.31 · Free energy at inverse temperature zero](../results/DirectedPolymer.normalizedFreeEnergy_zero.md) · [JSON](../results/DirectedPolymer.normalizedFreeEnergy_zero.json)

```lean
import DirectedPolymer.FreeEnergy.Limits
#check DirectedPolymer.normalizedFreeEnergy_zero
```

[Theorem 5.32 · Monotonicity of normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_le_of_temperature_le.md) · [JSON](../results/DirectedPolymer.normalizedFreeEnergy_le_of_temperature_le.json)

```lean
import DirectedPolymer.FreeEnergy.Limits
#check DirectedPolymer.normalizedFreeEnergy_le_of_temperature_le
```

[Theorem 5.33 · Limit of the unnormalized free energy](../results/DirectedPolymer.original_expected_log_partition_function_tendsto.md) · [JSON](../results/DirectedPolymer.original_expected_log_partition_function_tendsto.json)

```lean
import DirectedPolymer.FreeEnergy.Limits
#check DirectedPolymer.original_expected_log_partition_function_tendsto
```

## The second-moment threshold

[Definition 5.34 · Critical inverse temperature for bounded second moments](../results/DirectedPolymer.l2CriticalInverseTemperature.md) · [JSON](../results/DirectedPolymer.l2CriticalInverseTemperature.json)

```lean
import DirectedPolymer.FreeEnergyAndL2
#check DirectedPolymer.l2CriticalInverseTemperature
```

## Convexity and the critical point

[Theorem 5.35 · Convexity of finite-volume free energy before normalization](../results/DirectedPolymer.finiteFreeEnergy_convex.md) · [JSON](../results/DirectedPolymer.finiteFreeEnergy_convex.json)

```lean
import DirectedPolymer.FreeEnergyAndL2
#check DirectedPolymer.finiteFreeEnergy_convex
```

[Theorem 5.36 · Convexity of limiting free energy before normalization](../results/DirectedPolymer.freeEnergy_convex.md) · [JSON](../results/DirectedPolymer.freeEnergy_convex.json)

```lean
import DirectedPolymer.FreeEnergyAndL2
#check DirectedPolymer.freeEnergy_convex
```

[Theorem 5.37 · Variation of finite-volume normalized free energy](../results/DirectedPolymer.normalizedFiniteFreeEnergy_sub_bounds.md) · [JSON](../results/DirectedPolymer.normalizedFiniteFreeEnergy_sub_bounds.json)

```lean
import DirectedPolymer.FreeEnergyAndL2
#check DirectedPolymer.normalizedFiniteFreeEnergy_sub_bounds
```

[Theorem 5.38 · Variation of limiting normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_sub_bounds.md) · [JSON](../results/DirectedPolymer.normalizedFreeEnergy_sub_bounds.json)

```lean
import DirectedPolymer.FreeEnergyAndL2
#check DirectedPolymer.normalizedFreeEnergy_sub_bounds
```

[Theorem 5.39 · Continuity and uniform convergence of free energies](../results/DirectedPolymer.freeEnergy_continuous_and_tendstoUniformly.md) · [JSON](../results/DirectedPolymer.freeEnergy_continuous_and_tendstoUniformly.json)

```lean
import DirectedPolymer.FreeEnergyAndL2
#check DirectedPolymer.freeEnergy_continuous_and_tendstoUniformly
```

[Theorem 5.2 · Zero normalized free energy up to the critical point](../results/DirectedPolymer.normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature.md) · [JSON](../results/DirectedPolymer.normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature.json)

```lean
import DirectedPolymer.FreeEnergyAndL2
#check DirectedPolymer.normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature
```

## Comparing the two critical inverse temperatures

[Theorem 5.40 · Monotonicity of the variance of a normalized weight](../results/DirectedPolymer.normalizedDisorderWeightVariance_mono_and_strictMono_of_finite.md) · [JSON](../results/DirectedPolymer.normalizedDisorderWeightVariance_mono_and_strictMono_of_finite.json)

```lean
import DirectedPolymer.FreeEnergyAndL2
#check DirectedPolymer.normalizedDisorderWeightVariance_mono_and_strictMono_of_finite
```

[Theorem 5.41 · Strict collision bound below the second-moment threshold](../results/DirectedPolymer.variance_mul_collisionGreenFunction_lt_one_of_lt_l2CriticalInverseTemperature.md) · [JSON](../results/DirectedPolymer.variance_mul_collisionGreenFunction_lt_one_of_lt_l2CriticalInverseTemperature.json)

```lean
import DirectedPolymer.FreeEnergyAndL2
#check DirectedPolymer.variance_mul_collisionGreenFunction_lt_one_of_lt_l2CriticalInverseTemperature
```

[Theorem 5.42 · Reverse collision bound above the second-moment threshold](../results/DirectedPolymer.one_lt_variance_mul_collisionGreenFunction_of_l2CriticalInverseTemperature_lt.md) · [JSON](../results/DirectedPolymer.one_lt_variance_mul_collisionGreenFunction_of_l2CriticalInverseTemperature_lt.json)

```lean
import DirectedPolymer.FreeEnergyAndL2
#check DirectedPolymer.one_lt_variance_mul_collisionGreenFunction_of_l2CriticalInverseTemperature_lt
```

[Theorem 5.43 · Second-moment threshold via uniform moment bounds](../results/DirectedPolymer.l2CriticalInverseTemperature_eq_sSup_of_bounded_second_moments.md) · [JSON](../results/DirectedPolymer.l2CriticalInverseTemperature_eq_sSup_of_bounded_second_moments.json)

```lean
import DirectedPolymer.FreeEnergyAndL2
#check DirectedPolymer.l2CriticalInverseTemperature_eq_sSup_of_bounded_second_moments
```

[Theorem 5.44 · The second-moment threshold is at most the weak-disorder threshold](../results/DirectedPolymer.l2CriticalInverseTemperature_le_criticalInverseTemperature.md) · [JSON](../results/DirectedPolymer.l2CriticalInverseTemperature_le_criticalInverseTemperature.json)

```lean
import DirectedPolymer.FreeEnergyAndL2
#check DirectedPolymer.l2CriticalInverseTemperature_le_criticalInverseTemperature
```

[Theorem 5.45 · Positivity criterion for the second-moment threshold](../results/DirectedPolymer.l2CriticalInverseTemperature_pos_iff.md) · [JSON](../results/DirectedPolymer.l2CriticalInverseTemperature_pos_iff.json)

```lean
import DirectedPolymer.FreeEnergyAndL2
#check DirectedPolymer.l2CriticalInverseTemperature_pos_iff
```

[Theorem 5.46 · Positive thresholds in affine dimension at least three](../results/DirectedPolymer.criticalInverseTemperatures_pos_of_three_le_supportAffineDimension.md) · [JSON](../results/DirectedPolymer.criticalInverseTemperatures_pos_of_three_le_supportAffineDimension.json)

```lean
import DirectedPolymer.FreeEnergyAndL2
#check DirectedPolymer.criticalInverseTemperatures_pos_of_three_le_supportAffineDimension
```

[Theorem 5.3 · Collision bound at the second-moment threshold](../results/DirectedPolymer.l2CriticalInverseTemperature_endpoint.md) · [JSON](../results/DirectedPolymer.l2CriticalInverseTemperature_endpoint.json)

```lean
import DirectedPolymer.FreeEnergyAndL2
#check DirectedPolymer.l2CriticalInverseTemperature_endpoint
```

## Related results from other topics

Each entry keeps its original number. Follow a title to read the assumptions and the full statement.

### Disorder phases and the two critical points

- [Definition 3.4 · Critical inverse temperature for weak disorder](../results/DirectedPolymer.criticalInverseTemperature.md) · Martingales and disorder phases
- [Theorem 7.3 · Negative normalized free energy implies strong disorder](../results/DirectedPolymer.strongDisorder_of_normalizedFreeEnergy_neg.md) · Changes of measure and coarse graining
- [Theorem 7.44 · Weak disorder implies zero normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_eq_zero_of_weakDisorder.md) · Changes of measure and coarse graining
- [Theorem 10.6 · Simultaneous vanishing of the two critical inverse temperatures](../results/DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero.md) · Collision and entropy criteria
- [Theorem 10.7 · Collision criterion for vanishing critical inverse temperatures](../results/DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top.md) · Collision and entropy criteria
- [Theorem 19.2 · For β ≥ 0, normalized free energy is negative exactly above the weak-disorder threshold](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md) · Changes of measure and negative free energy
- [Theorem 19.3 · Strong and very strong disorder for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md) · Changes of measure and negative free energy
- [Theorem 19.30 · Equivalence of strong and very strong disorder above the second-moment threshold](../results/DirectedPolymer.strongDisorder_iff_normalizedFreeEnergy_neg_of_l2CriticalInverseTemperature_lt.md) · Changes of measure and negative free energy

### Fractional moments and negative free energy

- [Theorem 7.4 · Normalized free energy bound from geometric bounds on moments](../results/DirectedPolymer.normalizedFreeEnergy_le_of_geometric_moment_bound.md) · Changes of measure and coarse graining
- [Theorem 7.6 · Weighted block criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction.md) · Changes of measure and coarse graining
- [Theorem 19.1 · Single-event criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell.md) · Changes of measure and negative free energy
- [Theorem 19.7 · Weighted criterion for negative free energy on one starting cell](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction_one_cell.md) · Changes of measure and negative free energy
- [Theorem 19.15 · Short-block criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_logarithmic_short_block_tail.md) · Changes of measure and negative free energy

### Free energy and overlap

- [Theorem 4.33 · Finite-volume free energy and predictive overlap](../results/DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds.md) · Second moments and convergence
- [Theorem 4.34 · Uniform bounds on free energy via predictive overlap](../results/DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds_on_Icc.md) · Second moments and convergence
- [Theorem 14.3 · Average endpoint overlap criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap.md) · Delocalization and removal of a layer
- [Theorem 14.15 · Finite-volume free energy bound via overlaps at successive durations](../results/DirectedPolymer.neg_normalizedFiniteFreeEnergy_le_average_expected_full_path_overlap_on_Icc.md) · Delocalization and removal of a layer
- [Theorem 15.2 · Derivative of normalized finite-volume free energy in Gaussian disorder](../results/DirectedPolymer.hasDerivAt_normalizedFiniteFreeEnergy_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.14 · Normalized finite-volume free energy as an overlap integral for Gaussian disorder](../results/DirectedPolymer.neg_normalizedFiniteFreeEnergy_eq_integral_overlap_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.15 · Limiting mean overlap for Gaussian disorder when the normalized free energy is differentiable](../results/DirectedPolymer.tendsto_expected_full_path_overlap_of_differentiable_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.16 · Quadratic lower bound on −F_N in terms of mean overlap for Gaussian disorder](../results/DirectedPolymer.expected_full_path_overlap_sq_le_neg_normalizedFiniteFreeEnergy_gaussian.md) · Site weights, Gaussian disorder and concentration

### Annealed free energy and comparisons

- [Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · Paths and partition functions
- [Theorem 11.15 · Comparison of normalized free energies by convex order](../results/DirectedPolymer.normalizedFreeEnergy_le_of_convexOrder.md) · Convex order and disorder phases

### Further reading

- [Definition 3.1 · Weak disorder](../results/DirectedPolymer.WeakDisorder.md) · Martingales and disorder phases
