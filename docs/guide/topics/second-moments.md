# Second moments and convergence

Check the sharp criterion, estimate the error in mean square or study a predicted endpoint.

[Compare with the literature](../comparisons.html#topic-4) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Read in a browser](second-moments.html)

## Two walks in one environment

[Definition 4.4 · Collision count at positive times](../results/DirectedPolymer.pathCollisionLocalTime.md) · [JSON](../results/DirectedPolymer.pathCollisionLocalTime.json)

```lean
import DirectedPolymer.CollisionSecondMoments
#check DirectedPolymer.pathCollisionLocalTime
```

[Definition 4.5 · Meeting probability at a fixed time](../results/DirectedPolymer.referenceWalkCollisionProbability.md) · [JSON](../results/DirectedPolymer.referenceWalkCollisionProbability.json)

```lean
import DirectedPolymer.CollisionSecondMoments
#check DirectedPolymer.referenceWalkCollisionProbability
```

[Definition 4.6 · Collision Green function](../results/DirectedPolymer.referenceWalkCollisionGreenFunction.md) · [JSON](../results/DirectedPolymer.referenceWalkCollisionGreenFunction.json)

```lean
import DirectedPolymer.CollisionSecondMoments
#check DirectedPolymer.referenceWalkCollisionGreenFunction
```

[Definition 4.7 · Variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeightVariance.md) · [JSON](../results/DirectedPolymer.normalizedDisorderWeightVariance.json)

```lean
import DirectedPolymer.CollisionSecondMoments
#check DirectedPolymer.normalizedDisorderWeightVariance
```

[Theorem 4.8 · Meeting probability from transition probabilities](../results/DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq.md) · [JSON](../results/DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq.json)

```lean
import DirectedPolymer.CollisionSecondMoments
#check DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq
```

[Theorem 4.9 · Finiteness of the variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance.md) · [JSON](../results/DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance.json)

```lean
import DirectedPolymer.CollisionSecondMoments
#check DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance
```

[Theorem 4.10 · Second moment from the collision count](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_second_moment_eq_collision_moment.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_second_moment_eq_collision_moment.json)

```lean
import DirectedPolymer.CollisionSecondMoments
#check DirectedPolymer.normalizedPointToPlanePartitionFunction_second_moment_eq_collision_moment
```

[Theorem 4.11 · Geometric bound on exponential moments of the collision count](../results/DirectedPolymer.referenceWalk_collision_moment_le_of_variance_mul_green_lt_one.md) · [JSON](../results/DirectedPolymer.referenceWalk_collision_moment_le_of_variance_mul_green_lt_one.json)

```lean
import DirectedPolymer.CollisionSecondMoments
#check DirectedPolymer.referenceWalk_collision_moment_le_of_variance_mul_green_lt_one
```

[Theorem 4.12 · Exact limit of the collision generating function](../results/DirectedPolymer.referenceWalk_collision_moment_monotone_and_iSup.md) · [JSON](../results/DirectedPolymer.referenceWalk_collision_moment_monotone_and_iSup.json)

```lean
import DirectedPolymer.SharpSecondMoments
#check DirectedPolymer.referenceWalk_collision_moment_monotone_and_iSup
```

## The criterion and its consequences

[Theorem 4.1 · Sharp second-moment criterion](../results/DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion.json)

```lean
import DirectedPolymer.SharpSecondMoments
#check DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion
```

[Theorem 4.13 · Weak disorder under the second-moment condition](../results/DirectedPolymer.normalizedPointToPlane_second_moment_bound_and_weakDisorder.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlane_second_moment_bound_and_weakDisorder.json)

```lean
import DirectedPolymer.CollisionSecondMoments
#check DirectedPolymer.normalizedPointToPlane_second_moment_bound_and_weakDisorder
```

[Theorem 4.14 · Collision criterion for convergence in L²](../results/DirectedPolymer.normalizedPointToPlane_tendsto_L2_iff_variance_mul_green_lt_one.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlane_tendsto_L2_iff_variance_mul_green_lt_one.json)

```lean
import DirectedPolymer.PredictiveOverlapAndSecondMoments
#check DirectedPolymer.normalizedPointToPlane_tendsto_L2_iff_variance_mul_green_lt_one
```

[Theorem 4.15 · Second moment of the limit in the L² regime](../results/DirectedPolymer.normalizedPointToPlane_limit_second_moment_of_variance_mul_green_lt_one.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlane_limit_second_moment_of_variance_mul_green_lt_one.json)

```lean
import DirectedPolymer.PredictiveOverlapAndSecondMoments
#check DirectedPolymer.normalizedPointToPlane_limit_second_moment_of_variance_mul_green_lt_one
```

[Theorem 4.16 · Infinite second moment of the limit outside the L² regime in weak disorder](../results/DirectedPolymer.normalizedPointToPlane_limit_second_moment_eq_top_of_weakDisorder.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlane_limit_second_moment_eq_top_of_weakDisorder.json)

```lean
import DirectedPolymer.PredictiveOverlapAndSecondMoments
#check DirectedPolymer.normalizedPointToPlane_limit_second_moment_eq_top_of_weakDisorder
```

[Theorem 4.17 · Supremum of the mean squared deviation of Wₙ from one](../results/DirectedPolymer.normalizedPointToPlane_iSup_mean_square_deviation_from_one.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlane_iSup_mean_square_deviation_from_one.json)

```lean
import DirectedPolymer.PredictiveOverlapAndSecondMoments
#check DirectedPolymer.normalizedPointToPlane_iSup_mean_square_deviation_from_one
```

[Theorem 4.3 · Uniform second-moment bounds at small inverse temperature](../results/DirectedPolymer.normalizedPointToPlane_uniform_small_beta_and_weakDisorder.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlane_uniform_small_beta_and_weakDisorder.json)

```lean
import DirectedPolymer.PredictiveOverlapAndSecondMoments
#check DirectedPolymer.normalizedPointToPlane_uniform_small_beta_and_weakDisorder
```

## Convergence and its rate

[Theorem 4.2 · Bounded second moments and convergence in L²](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_bounded_second_moments_iff_tendsto_L2.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_bounded_second_moments_iff_tendsto_L2.json)

```lean
import DirectedPolymer.L2AndConcentration
#check DirectedPolymer.normalizedPointToPlanePartitionFunction_bounded_second_moments_iff_tendsto_L2
```

[Theorem 4.18 · Mean squared error from the second moment of the limit](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_limit_second_moment_and_mean_square_error.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_limit_second_moment_and_mean_square_error.json)

```lean
import DirectedPolymer.L2AndConcentration
#check DirectedPolymer.normalizedPointToPlanePartitionFunction_limit_second_moment_and_mean_square_error
```

[Theorem 4.19 · L² convergence under the second-moment condition](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_tendsto_L2_of_variance_mul_green_lt_one.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_tendsto_L2_of_variance_mul_green_lt_one.json)

```lean
import DirectedPolymer.L2AndConcentration
#check DirectedPolymer.normalizedPointToPlanePartitionFunction_tendsto_L2_of_variance_mul_green_lt_one
```

[Theorem 4.20 · Tail of a defective renewal measure](../results/DirectedPolymer.tendsto_renewalMassFunction_tail_div_gap_tail.md) · [JSON](../results/DirectedPolymer.tendsto_renewalMassFunction_tail_div_gap_tail.json)

```lean
import DirectedPolymer.MeanSquareConvergenceRate
#check DirectedPolymer.tendsto_renewalMassFunction_tail_div_gap_tail
```

[Theorem 4.21 · Asymptotic ratio of the mean squared error to the tail sum of collision probabilities](../results/DirectedPolymer.normalizedPointToPlane_tendsto_mean_square_error_div_collision_tail.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlane_tendsto_mean_square_error_div_collision_tail.json)

```lean
import DirectedPolymer.MeanSquareConvergenceRate
#check DirectedPolymer.normalizedPointToPlane_tendsto_mean_square_error_div_collision_tail
```

[Theorem 4.22 · Two-sided power bounds for the mean squared error](../results/DirectedPolymer.normalizedPointToPlane_mean_square_error_two_sided_of_memLp.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlane_mean_square_error_two_sided_of_memLp.json)

```lean
import DirectedPolymer.MeanSquareConvergenceRate
#check DirectedPolymer.normalizedPointToPlane_mean_square_error_two_sided_of_memLp
```

## Concentration of the log partition function

[Theorem 4.23 · Centered log partition function under normalization](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_eq_normalized.md) · [JSON](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_eq_normalized.json)

```lean
import DirectedPolymer.L2AndConcentration
#check DirectedPolymer.log_pointToPlanePartitionFunction_centered_eq_normalized
```

[Theorem 4.24 · Exponential moment bound near zero for the centered log partition function](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le.md) · [JSON](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le.json)

```lean
import DirectedPolymer.L2AndConcentration
#check DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le
```

[Theorem 4.25 · Two-sided deviations of the log partition function](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_tail_le.md) · [JSON](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_tail_le.json)

```lean
import DirectedPolymer.L2AndConcentration
#check DirectedPolymer.log_pointToPlanePartitionFunction_centered_tail_le
```

[Theorem 4.26 · Expected maximum of absolute centered log partition functions](../results/DirectedPolymer.integral_max_abs_centered_log_pointToPlanePartitionFunction_le.md) · [JSON](../results/DirectedPolymer.integral_max_abs_centered_log_pointToPlanePartitionFunction_le.json)

```lean
import DirectedPolymer.L2AndConcentration
#check DirectedPolymer.integral_max_abs_centered_log_pointToPlanePartitionFunction_le
```

## Predicting the next endpoint

[Definition 4.27 · Predictive endpoint distribution](../results/DirectedPolymer.predictiveEndpointProbability.md) · [JSON](../results/DirectedPolymer.predictiveEndpointProbability.json)

```lean
import DirectedPolymer.PredictiveOverlapAndSecondMoments
#check DirectedPolymer.predictiveEndpointProbability
```

[Definition 4.28 · Predictive endpoint overlap](../results/DirectedPolymer.predictiveEndpointOverlap.md) · [JSON](../results/DirectedPolymer.predictiveEndpointOverlap.json)

```lean
import DirectedPolymer.PredictiveOverlapAndSecondMoments
#check DirectedPolymer.predictiveEndpointOverlap
```

[Theorem 4.29 · Normalization of the predictive endpoint distribution](../results/DirectedPolymer.predictiveEndpointProbability_normalization_and_overlap_bounds.md) · [JSON](../results/DirectedPolymer.predictiveEndpointProbability_normalization_and_overlap_bounds.json)

```lean
import DirectedPolymer.PredictiveOverlapAndSecondMoments
#check DirectedPolymer.predictiveEndpointProbability_normalization_and_overlap_bounds
```

[Theorem 4.30 · Partition function ratio after adding one layer](../results/DirectedPolymer.normalizedPointToPlane_ratio_eq_predictive_weighted_mean.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlane_ratio_eq_predictive_weighted_mean.json)

```lean
import DirectedPolymer.PredictiveOverlapAndSecondMoments
#check DirectedPolymer.normalizedPointToPlane_ratio_eq_predictive_weighted_mean
```

[Theorem 4.31 · Bounds on the first two moments of minus the logarithm of a weighted mean](../results/DirectedPolymer.weightedMean_log_expectation_and_second_moment_le.md) · [JSON](../results/DirectedPolymer.weightedMean_log_expectation_and_second_moment_le.json)

```lean
import DirectedPolymer.PredictiveOverlapAndSecondMoments
#check DirectedPolymer.weightedMean_log_expectation_and_second_moment_le
```

[Theorem 4.32 · Lower bound on minus the expected logarithm of a weighted mean](../results/DirectedPolymer.weightedMean_neg_log_expectation_ge.md) · [JSON](../results/DirectedPolymer.weightedMean_neg_log_expectation_ge.json)

```lean
import DirectedPolymer.PredictiveOverlapAndSecondMoments
#check DirectedPolymer.weightedMean_neg_log_expectation_ge
```

[Theorem 4.33 · Finite-volume free energy and predictive overlap](../results/DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds.md) · [JSON](../results/DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds.json)

```lean
import DirectedPolymer.PredictiveOverlapAndSecondMoments
#check DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds
```

[Theorem 4.34 · Uniform bounds on free energy via predictive overlap](../results/DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds_on_Icc.md) · [JSON](../results/DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds_on_Icc.json)

```lean
import DirectedPolymer.PredictiveOverlapAndSecondMoments
#check DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds_on_Icc
```

## Related results from other topics

Each entry keeps its original number. Follow a title to read the assumptions and the full statement.

### Meetings and the second-moment criterion

- [Theorem 1.50 · Second-moment criterion via the meeting probability](../results/DirectedPolymer.normalizedPointToPlane_second_moment_iff_meeting_probability.md) · Paths and partition functions
- [Theorem 1.51 · Second-moment criterion via exponential moments](../results/DirectedPolymer.normalizedPointToPlane_second_moment_iff_exp_mul_meeting_probability.md) · Paths and partition functions
- [Theorem 2.2 · Finite collision sum for simple symmetric walks in dimension at least three](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_simpleSymmetric_lt_top.md) · Random walks and collisions
- [Theorem 2.11 · Finite collision sum in affine dimension at least three](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_lt_top.md) · Random walks and collisions
- [Theorem 10.3 · Weak disorder up to the second-moment boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.md) · Collision and entropy criteria
- [Theorem 10.13 · A uniform moment bound of some order above one up to the L² boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_uniform_partition_moment_of_variance_mul_green_le_one.md) · Collision and entropy criteria

### The second-moment threshold

- [Theorem 5.3 · Collision bound at the second-moment threshold](../results/DirectedPolymer.l2CriticalInverseTemperature_endpoint.md) · Free energy and critical points
- [Definition 5.34 · Critical inverse temperature for bounded second moments](../results/DirectedPolymer.l2CriticalInverseTemperature.md) · Free energy and critical points
- [Theorem 5.41 · Strict collision bound below the second-moment threshold](../results/DirectedPolymer.variance_mul_collisionGreenFunction_lt_one_of_lt_l2CriticalInverseTemperature.md) · Free energy and critical points
- [Theorem 5.42 · Reverse collision bound above the second-moment threshold](../results/DirectedPolymer.one_lt_variance_mul_collisionGreenFunction_of_l2CriticalInverseTemperature_lt.md) · Free energy and critical points
- [Theorem 5.43 · Second-moment threshold via uniform moment bounds](../results/DirectedPolymer.l2CriticalInverseTemperature_eq_sSup_of_bounded_second_moments.md) · Free energy and critical points
- [Theorem 5.44 · The second-moment threshold is at most the weak-disorder threshold](../results/DirectedPolymer.l2CriticalInverseTemperature_le_criticalInverseTemperature.md) · Free energy and critical points
- [Theorem 5.45 · Positivity criterion for the second-moment threshold](../results/DirectedPolymer.l2CriticalInverseTemperature_pos_iff.md) · Free energy and critical points

### Renewal formulas and mixed second moments

- [Theorem 9.2 · Total renewal mass for a defective renewal law](../results/DirectedPolymer.renewalMassFunction_summable_and_tsum_of_tsum_lt_one.md) · Renewal equations and second moments
- [Theorem 13.1 · Mixed second moment for unequal durations](../results/DirectedPolymer.normalizedPointToPlane_mixed_second_moment.md) · Spatial covariance and meetings of two paths
- [Theorem 13.11 · Limiting spatial covariance and a finite-time error bound](../results/DirectedPolymer.normalizedPointToPlane_covariance_limit_and_error.md) · Spatial covariance and meetings of two paths
- [Theorem 13.12 · Mixed second moment for two starting distributions](../results/DirectedPolymer.normalizedPointToPlane_averaged_mixed_second_moment.md) · Spatial covariance and meetings of two paths
- [Theorem 13.13 · Renewal representation of the second moment](../results/DirectedPolymer.normalizedPointToPlane_second_moments_eq_renewal_sums.md) · Spatial covariance and meetings of two paths
- [Theorem 13.14 · Transition-averaged mixed second moments and covariance](../results/DirectedPolymer.normalizedPointToPlane_transition_averaged_mixed_second_moment_and_covariance.md) · Spatial covariance and meetings of two paths
- [Theorem 18.3 · Second moment at a fixed degree of the polymer expansion](../results/DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md) · Polynomial chaos and the polymer expansion

### Rates of convergence and Brownian limits

- [Theorem 17.36 · Rate of convergence in mean of Wₙ in the L² regime](../results/DirectedPolymer.normalizedPointToPlane_mean_abs_error_le_of_second_moment.md) · Invariance principles and Brownian motion
- [Theorem 17.3 · Almost sure Brownian limit of finite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · Invariance principles and Brownian motion
- [Theorem 17.37 · Almost sure Brownian limit of infinite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · Invariance principles and Brownian motion

### Further reading

- [Theorem 7.44 · Weak disorder implies zero normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_eq_zero_of_weakDisorder.md) · Changes of measure and coarse graining
