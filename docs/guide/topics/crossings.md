# Crossings and moments in weak disorder

Check whether a bound is uniform over durations or for a fixed horizon. Compare positive moments, negative moments and logarithms.

[Compare with the literature](../comparisons.html#topic-12) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Read in a browser](crossings.html)

## The first upward crossing

[Definition 12.4 · First crossing time after time zero](../results/DirectedPolymer.firstCrossingTime.md) · [JSON](../results/DirectedPolymer.firstCrossingTime.json)

```lean
import DirectedPolymer.Frozen.StoppedMoments.B3
#check DirectedPolymer.firstCrossingTime
```

[Definition 12.5 · Value at the first crossing](../results/DirectedPolymer.valueAtFirstCrossing.md) · [JSON](../results/DirectedPolymer.valueAtFirstCrossing.json)

```lean
import DirectedPolymer.Frozen.StoppedMoments.B3
#check DirectedPolymer.valueAtFirstCrossing
```

[Theorem 12.6 · Characterization of the first crossing time](../results/DirectedPolymer.firstCrossingTime_and_valueAtFirstCrossing.md) · [JSON](../results/DirectedPolymer.firstCrossingTime_and_valueAtFirstCrossing.json)

```lean
import DirectedPolymer.Frozen.FirstCrossings.A1
#check DirectedPolymer.firstCrossingTime_and_valueAtFirstCrossing
```

[Theorem 12.7 · The first crossing is a stopping time](../results/DirectedPolymer.isStoppingTime_firstCrossingTime_normalizedPointToPlane.md) · [JSON](../results/DirectedPolymer.isStoppingTime_firstCrossingTime_normalizedPointToPlane.json)

```lean
import DirectedPolymer.Frozen.FirstCrossings.A1
#check DirectedPolymer.isStoppingTime_firstCrossingTime_normalizedPointToPlane
```

[Theorem 12.8 · Decomposition of the mean at the first crossing](../results/DirectedPolymer.normalizedPointToPlane_first_crossing_decomposition.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlane_first_crossing_decomposition.json)

```lean
import DirectedPolymer.Frozen.FirstCrossings.A1
#check DirectedPolymer.normalizedPointToPlane_first_crossing_decomposition
```

[Theorem 12.9 · Limiting mean identity and crossing probability bound](../results/DirectedPolymer.normalizedPointToPlane_first_crossing_identity_and_probability_le.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlane_first_crossing_identity_and_probability_le.json)

```lean
import DirectedPolymer.Frozen.FirstCrossings.A2
#check DirectedPolymer.normalizedPointToPlane_first_crossing_identity_and_probability_le
```

[Theorem 12.10 · Disorder phases from the mean at the first crossing](../results/DirectedPolymer.disorderPhases_iff_first_crossing_mean.md) · [JSON](../results/DirectedPolymer.disorderPhases_iff_first_crossing_mean.json)

```lean
import DirectedPolymer.Frozen.FirstCrossings.A3
#check DirectedPolymer.disorderPhases_iff_first_crossing_mean
```

## Positive moments

[Theorem 12.11 · Finite-time moment bound from a single site](../results/DirectedPolymer.normalizedPointToPlane_moment_le_single_site_moment_pow.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlane_moment_le_single_site_moment_pow.json)

```lean
import DirectedPolymer.Frozen.StoppedMoments.B3
#check DirectedPolymer.normalizedPointToPlane_moment_le_single_site_moment_pow
```

[Theorem 12.1 · Weak disorder criterion via a uniform moment bound of order 1 < p < 2](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md) · [JSON](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.json)

```lean
import DirectedPolymer.Frozen.StoppedMoments.C3
#check DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound
```

## Downward crossings and negative moments

[Theorem 12.2 · Weak disorder criterion via a uniform negative moment bound](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.md) · [JSON](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.json)

```lean
import DirectedPolymer.Frozen.NegativeMomentsAndCollisions.A4
#check DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound
```

[Theorem 12.3 · First downward crossing criterion for a fixed negative moment](../results/DirectedPolymer.uniform_negative_moment_bound_iff_first_downcrossing_moment.md) · [JSON](../results/DirectedPolymer.uniform_negative_moment_bound_iff_first_downcrossing_moment.json)

```lean
import DirectedPolymer.Frozen.NegativeMoments.A3
#check DirectedPolymer.uniform_negative_moment_bound_iff_first_downcrossing_moment
```

[Theorem 12.12 · Monotone convergence of negative moments](../results/DirectedPolymer.normalizedPointToPlane_negative_moment_limit_and_supremum.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlane_negative_moment_limit_and_supremum.json)

```lean
import DirectedPolymer.Frozen.NegativeMoments.B1
#check DirectedPolymer.normalizedPointToPlane_negative_moment_limit_and_supremum
```

[Theorem 12.13 · Lower tail of the all-time infimum of the normalized partition function](../results/DirectedPolymer.measure_inf_normalizedPointToPlane_le.md) · [JSON](../results/DirectedPolymer.measure_inf_normalizedPointToPlane_le.json)

```lean
import DirectedPolymer.Frozen.NegativeMoments.B2
#check DirectedPolymer.measure_inf_normalizedPointToPlane_le
```

## Logarithms of the partition function

[Theorem 12.14 · Positive moments of the supremum of |log Wₙ|](../results/DirectedPolymer.normalizedPointToPlane_log_maximal_moment_lt_top.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlane_log_maximal_moment_lt_top.json)

```lean
import DirectedPolymer.Frozen.NegativeMoments.B3
#check DirectedPolymer.normalizedPointToPlane_log_maximal_moment_lt_top
```

[Theorem 12.15 · Almost sure and Lᵖ convergence of log Wₙ for every p > 0](../results/DirectedPolymer.normalizedPointToPlane_log_tendsto_Lp.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlane_log_tendsto_Lp.json)

```lean
import DirectedPolymer.Frozen.NegativeMoments.B4
#check DirectedPolymer.normalizedPointToPlane_log_tendsto_Lp
```

## Related results from other topics

Each entry keeps its original number. Follow a title to read the assumptions and the full statement.

### Moments of the limit and of the supremum

- [Theorem 3.24 · Convergence of fractional moments of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_fractional_moments_tendsto.md) · Martingales and disorder phases
- [Theorem 3.25 · Maximal and fractional moments in strong disorder](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_strong_disorder_consequences.md) · Martingales and disorder phases
- [Theorem 4.15 · Second moment of the limit in the L² regime](../results/DirectedPolymer.normalizedPointToPlane_limit_second_moment_of_variance_mul_green_lt_one.md) · Second moments and convergence
- [Theorem 4.16 · Infinite second moment of the limit outside the L² regime in weak disorder](../results/DirectedPolymer.normalizedPointToPlane_limit_second_moment_eq_top_of_weakDisorder.md) · Second moments and convergence
- [Theorem 11.16 · Weak disorder and integrability of the all-time supremum of Wₙ](../results/DirectedPolymer.weakDisorder_iff_lintegral_iSup_lt_top.md) · Convex order and disorder phases
- [Theorem 19.24 · Uniform comparison of expected point-to-plane and point-to-point suprema](../results/DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison_uniform.md) · Changes of measure and negative free energy
- [Theorem 19.25 · Comparison of expected partition function suprema for a fixed walk](../results/DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison.md) · Changes of measure and negative free energy
- [Theorem 19.26 · Infinite expectation of the supremum of normalized point-to-point partition functions](../results/DirectedPolymer.expected_normalizedPointToPointPartitionFunctionSupremum_eq_top.md) · Changes of measure and negative free energy
- [Theorem 19.27 · Lower bounds for the tail of the point-to-point supremum at arbitrarily high levels](../results/DirectedPolymer.arbitrarily_large_endpoint_exceedances_of_strongDisorder.md) · Changes of measure and negative free energy

### Moment bounds and the integrability exponent

- [Definition 11.17 · Integrability exponent of the normalized partition function](../results/DirectedPolymer.partitionFunctionIntegrabilityExponent.md) · Convex order and disorder phases
- [Theorem 11.18 · Comparison of integrability exponents by convex order](../results/DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_convexOrder.md) · Convex order and disorder phases
- [Theorem 11.19 · Integrability exponent as a function of inverse temperature](../results/DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_inverseTemperature_le.md) · Convex order and disorder phases
- [Theorem 13.17 · Exponential collision bound from a negative moment](../results/DirectedPolymer.polymer_collision_exponential_moment_le_of_inverse_moment.md) · Spatial covariance and meetings of two paths
- [Theorem 15.1 · Real moments of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_real_moment.md) · Site weights, Gaussian disorder and concentration
- [Theorem 10.13 · A uniform moment bound of some order above one up to the L² boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_uniform_partition_moment_of_variance_mul_green_le_one.md) · Collision and entropy criteria

### Restarting at a first crossing

- [Theorem 19.19 · Restarting when a normalized point-to-point partition function exceeds a threshold](../results/DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum_restart.md) · Changes of measure and negative free energy
- [Theorem 19.20 · Iteration of the restart bound for normalized point-to-point partition functions](../results/DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum_restart_pow.md) · Changes of measure and negative free energy
- [Theorem 19.21 · Short-block tail bounds from large values of point-to-point partition functions](../results/DirectedPolymer.logarithmic_short_block_tail_of_arbitrarily_large_endpoint_exceedances.md) · Changes of measure and negative free energy

### Further reading

- [Theorem 10.2 · Entropy criterion for strong disorder](../results/DirectedPolymer.strongDisorder_of_incrementEntropy_lt_klDiv.md) · Collision and entropy criteria
- [Theorem 13.23 · Uniform exponential moments of the meeting count and its conditional mean](../results/DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap.md) · Spatial covariance and meetings of two paths
