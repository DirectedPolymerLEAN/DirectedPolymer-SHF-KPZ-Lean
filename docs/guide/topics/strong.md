# Changes of measure and negative free energy

Pass from a change of measure to a fractional moment bound. Check the extra conditions before identifying strong disorder with negative free energy.

[Compare with the literature](../comparisons.html#topic-19) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Read in a browser](strong.html)

## A tilt along a path

[Theorem 19.4 · Pathwise representation of size bias](../results/DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_eq_tsum_pathTiltedDisorderMeasure.md) · [JSON](../results/DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_eq_tsum_pathTiltedDisorderMeasure.json)

```lean
import DirectedPolymer.Frozen.PathTiltAndSingleCell.PathAverage
#check DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_eq_tsum_pathTiltedDisorderMeasure
```

[Theorem 19.5 · Restricting a path tilt to a finite block](../results/DirectedPolymer.lintegral_pathTiltedDisorderMeasure_eq_lintegral_block_tilt.md) · [JSON](../results/DirectedPolymer.lintegral_pathTiltedDisorderMeasure_eq_lintegral_block_tilt.json)

```lean
import DirectedPolymer.Frozen.PathTiltAndSingleCell.BlockRestriction
#check DirectedPolymer.lintegral_pathTiltedDisorderMeasure_eq_lintegral_block_tilt
```

[Theorem 19.6 · Separating good and exceptional paths under a tilt](../results/DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_le_of_good_paths.md) · [JSON](../results/DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_le_of_good_paths.json)

```lean
import DirectedPolymer.Frozen.PathTiltAndSingleCell.GoodPaths
#check DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_le_of_good_paths
```

[Theorem 19.7 · Weighted criterion for negative free energy on one starting cell](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction_one_cell.md) · [JSON](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction_one_cell.json)

```lean
import DirectedPolymer.Frozen.PathTiltAndSingleCell.WeightedCriterion
#check DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction_one_cell
```

[Theorem 19.1 · Single-event criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell.md) · [JSON](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell.json)

```lean
import DirectedPolymer.Frozen.PathTiltAndSingleCell.EventCriterion
#check DirectedPolymer.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell
```

[Theorem 19.8 · Single-event criterion at exponent one half for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_le_neg_two_mul_log_two_div_of_sizeBiasedDisorderMeasure_event.md) · [JSON](../results/DirectedPolymer.normalizedFreeEnergy_le_neg_two_mul_log_two_div_of_sizeBiasedDisorderMeasure_event.json)

```lean
import DirectedPolymer.Frozen.PathTiltAndSingleCell.HalfMomentCriterion
#check DirectedPolymer.normalizedFreeEnergy_le_neg_two_mul_log_two_div_of_sizeBiasedDisorderMeasure_event
```

## Exceedances and fractional moments

[Theorem 19.9 · Lower bound on event mass under a change of measure](../results/DirectedPolymer.mul_measure_le_withDensity_of_le_on.md) · [JSON](../results/DirectedPolymer.mul_measure_le_withDensity_of_le_on.json)

```lean
import DirectedPolymer.Frozen.ShortBlockTails.WeightedMeasureLowerBound
#check DirectedPolymer.mul_measure_le_withDensity_of_le_on
```

[Theorem 19.10 · Tail probabilities under size bias](../results/DirectedPolymer.mul_probability_lt_normalizedPointToPlanePartitionFunction_le_sizeBiasedDisorderMeasure.md) · [JSON](../results/DirectedPolymer.mul_probability_lt_normalizedPointToPlanePartitionFunction_le_sizeBiasedDisorderMeasure.json)

```lean
import DirectedPolymer.Frozen.ShortBlockTails.SizeBiasedTail
#check DirectedPolymer.mul_probability_lt_normalizedPointToPlanePartitionFunction_le_sizeBiasedDisorderMeasure
```

[Theorem 19.11 · Union bound for a block exceedance](../results/DirectedPolymer.probability_blockPartitionFunctionExceedanceEvent_le.md) · [JSON](../results/DirectedPolymer.probability_blockPartitionFunctionExceedanceEvent_le.json)

```lean
import DirectedPolymer.Frozen.ShortBlockTails.ExceedanceProbability
#check DirectedPolymer.probability_blockPartitionFunctionExceedanceEvent_le
```

[Theorem 19.12 · Probability of no block exceedance under size bias](../results/DirectedPolymer.sizeBiasedDisorderMeasure_compl_blockPartitionFunctionExceedanceEvent_le.md) · [JSON](../results/DirectedPolymer.sizeBiasedDisorderMeasure_compl_blockPartitionFunctionExceedanceEvent_le.json)

```lean
import DirectedPolymer.Frozen.ShortBlockTails.SizeBiasedComplement
#check DirectedPolymer.sizeBiasedDisorderMeasure_compl_blockPartitionFunctionExceedanceEvent_le
```

[Theorem 19.13 · Fractional moment bound from a block event](../results/DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_block_tail.md) · [JSON](../results/DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_block_tail.json)

```lean
import DirectedPolymer.Frozen.ShortBlockTails.FractionalMomentBound
#check DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_block_tail
```

[Theorem 19.14 · Decay of fractional moments from a short-block tail bound](../results/DirectedPolymer.tendsto_mul_integral_rpow_of_logarithmic_short_block_tail.md) · [JSON](../results/DirectedPolymer.tendsto_mul_integral_rpow_of_logarithmic_short_block_tail.json)

```lean
import DirectedPolymer.Frozen.ShortBlockTails.FractionalMomentDecay
#check DirectedPolymer.tendsto_mul_integral_rpow_of_logarithmic_short_block_tail
```

[Theorem 19.15 · Short-block criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_logarithmic_short_block_tail.md) · [JSON](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_logarithmic_short_block_tail.json)

```lean
import DirectedPolymer.Frozen.ShortBlockTails.NegativeFreeEnergy
#check DirectedPolymer.normalizedFreeEnergy_neg_of_logarithmic_short_block_tail
```

## Suprema of point-to-point partition functions and the restart argument

[Definition 19.16 · Supremum of the normalized point-to-plane partition function up to a fixed time](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionSupremum.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionSupremum.json)

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.A1
#check DirectedPolymer.normalizedPointToPlanePartitionFunctionSupremum
```

[Definition 19.17 · Supremum of the normalized point-to-point partition function over times and endpoints](../results/DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum.md) · [JSON](../results/DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum.json)

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.A1
#check DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum
```

[Theorem 19.18 · Almost everywhere measurability and mean bounds for suprema of normalized partition functions](../results/DirectedPolymer.normalizedPartitionFunctionSuprema_first_moment_bounds.md) · [JSON](../results/DirectedPolymer.normalizedPartitionFunctionSuprema_first_moment_bounds.json)

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.A1
#check DirectedPolymer.normalizedPartitionFunctionSuprema_first_moment_bounds
```

[Theorem 19.19 · Restarting when a normalized point-to-point partition function exceeds a threshold](../results/DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum_restart.md) · [JSON](../results/DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum_restart.json)

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.A2
#check DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum_restart
```

[Theorem 19.20 · Iteration of the restart bound for normalized point-to-point partition functions](../results/DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum_restart_pow.md) · [JSON](../results/DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum_restart_pow.json)

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.A3
#check DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum_restart_pow
```

[Theorem 19.21 · Short-block tail bounds from large values of point-to-point partition functions](../results/DirectedPolymer.logarithmic_short_block_tail_of_arbitrarily_large_endpoint_exceedances.md) · [JSON](../results/DirectedPolymer.logarithmic_short_block_tail_of_arbitrarily_large_endpoint_exceedances.json)

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.A4
#check DirectedPolymer.logarithmic_short_block_tail_of_arbitrarily_large_endpoint_exceedances
```

## Comparing the two maxima

[Definition 19.22 · Truncated collision Green function](../results/DirectedPolymer.truncatedCollisionGreenFunction.md) · [JSON](../results/DirectedPolymer.truncatedCollisionGreenFunction.json)

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.truncatedCollisionGreenFunction
```

[Theorem 19.23 · Identities for the truncated collision Green function](../results/DirectedPolymer.truncatedCollisionGreenFunction_identities.md) · [JSON](../results/DirectedPolymer.truncatedCollisionGreenFunction_identities.json)

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.truncatedCollisionGreenFunction_identities
```

[Theorem 19.24 · Uniform comparison of expected point-to-plane and point-to-point suprema](../results/DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison_uniform.md) · [JSON](../results/DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison_uniform.json)

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.B4
#check DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison_uniform
```

[Theorem 19.25 · Comparison of expected partition function suprema for a fixed walk](../results/DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison.md) · [JSON](../results/DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison.json)

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.B5
#check DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison
```

[Theorem 19.26 · Infinite expectation of the supremum of normalized point-to-point partition functions](../results/DirectedPolymer.expected_normalizedPointToPointPartitionFunctionSupremum_eq_top.md) · [JSON](../results/DirectedPolymer.expected_normalizedPointToPointPartitionFunctionSupremum_eq_top.json)

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.B6
#check DirectedPolymer.expected_normalizedPointToPointPartitionFunctionSupremum_eq_top
```

[Theorem 19.27 · Lower bounds for the tail of the point-to-point supremum at arbitrarily high levels](../results/DirectedPolymer.arbitrarily_large_endpoint_exceedances_of_strongDisorder.md) · [JSON](../results/DirectedPolymer.arbitrarily_large_endpoint_exceedances_of_strongDisorder.json)

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.B7
#check DirectedPolymer.arbitrarily_large_endpoint_exceedances_of_strongDisorder
```

[Theorem 19.28 · Short-block tails in strong disorder](../results/DirectedPolymer.logarithmic_short_block_tail_of_strongDisorder.md) · [JSON](../results/DirectedPolymer.logarithmic_short_block_tail_of_strongDisorder.json)

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.C1
#check DirectedPolymer.logarithmic_short_block_tail_of_strongDisorder
```

## Criticality and the disorder phases

[Theorem 19.29 · Negative normalized free energy in strong disorder when σ(β)² G > 1](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_strongDisorder_of_one_lt_variance_mul_green.md) · [JSON](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_strongDisorder_of_one_lt_variance_mul_green.json)

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.C2
#check DirectedPolymer.normalizedFreeEnergy_neg_of_strongDisorder_of_one_lt_variance_mul_green
```

[Theorem 19.30 · Equivalence of strong and very strong disorder above the second-moment threshold](../results/DirectedPolymer.strongDisorder_iff_normalizedFreeEnergy_neg_of_l2CriticalInverseTemperature_lt.md) · [JSON](../results/DirectedPolymer.strongDisorder_iff_normalizedFreeEnergy_neg_of_l2CriticalInverseTemperature_lt.json)

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.C3
#check DirectedPolymer.strongDisorder_iff_normalizedFreeEnergy_neg_of_l2CriticalInverseTemperature_lt
```

[Theorem 19.2 · For β ≥ 0, normalized free energy is negative exactly above the weak-disorder threshold](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md) · [JSON](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.json)

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.C4
#check DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt
```

[Theorem 19.31 · Weak disorder at criticality above the second-moment threshold](../results/DirectedPolymer.weakDisorder_at_criticalInverseTemperature_of_l2CriticalInverseTemperature_lt.md) · [JSON](../results/DirectedPolymer.weakDisorder_at_criticalInverseTemperature_of_l2CriticalInverseTemperature_lt.json)

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.C5
#check DirectedPolymer.weakDisorder_at_criticalInverseTemperature_of_l2CriticalInverseTemperature_lt
```

[Theorem 19.3 · Strong and very strong disorder for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md) · [JSON](../results/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.json)

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.C6
#check DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg
```

[Theorem 19.32 · Weak disorder at the critical inverse temperature for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature.md) · [JSON](../results/DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature.json)

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.C7
#check DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature
```

## Related results from other topics

Each entry keeps its original number. Follow a title to read the assumptions and the full statement.

### Negative free energy and disorder phases

- [Theorem 5.2 · Zero normalized free energy up to the critical point](../results/DirectedPolymer.normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature.md) · Free energy and critical points
- [Theorem 5.27 · Negative normalized free energy from fractional moments of point-to-point partition functions](../results/DirectedPolymer.normalized_free_energy_neg_of_endpoint_fractional_moment_sum_lt_one.md) · Free energy and critical points
- [Theorem 7.3 · Negative normalized free energy implies strong disorder](../results/DirectedPolymer.strongDisorder_of_normalizedFreeEnergy_neg.md) · Changes of measure and coarse graining
- [Theorem 7.44 · Weak disorder implies zero normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_eq_zero_of_weakDisorder.md) · Changes of measure and coarse graining
- [Theorem 10.11 · Strong disorder and divergence in probability of Wₙ under size bias](../results/DirectedPolymer.strongDisorder_iff_sizeBiased_tail_tendsto_one.md) · Collision and entropy criteria
- [Theorem 14.3 · Average endpoint overlap criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap.md) · Delocalization and removal of a layer

### Size bias, fractional moments and block estimates

- [Theorem 5.10 · Bounding a fractional moment under the original law by a change of measure](../results/DirectedPolymer.integrable_rpow_and_integral_rpow_le_finite_environment_tilt.md) · Free energy and critical points
- [Theorem 7.4 · Normalized free energy bound from geometric bounds on moments](../results/DirectedPolymer.normalizedFreeEnergy_le_of_geometric_moment_bound.md) · Changes of measure and coarse graining
- [Theorem 7.5 · Fractional moment iteration over a partition into cells](../results/DirectedPolymer.fractional_moment_bound_of_coarse_graining.md) · Changes of measure and coarse graining
- [Theorem 7.6 · Weighted block criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction.md) · Changes of measure and coarse graining
- [Theorem 7.12 · Square-root moment bound from a short-block tail](../results/DirectedPolymer.exists_small_sqrt_moment_simpleSymmetric_of_logarithmic_short_block_tail.md) · Changes of measure and coarse graining
- [Definition 7.14 · Logarithmic short-block tail condition](../results/DirectedPolymer.HasLogarithmicShortBlockTail.md) · Changes of measure and coarse graining
- [Theorem 7.20 · Fractional moment of a density via an event](../results/DirectedPolymer.lintegral_rpow_le_of_withDensity_event.md) · Changes of measure and coarse graining
- [Theorem 7.21 · Fractional moment bound for the normalized partition function via an event](../results/DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_sizeBiasedDisorderMeasure_event.md) · Changes of measure and coarse graining
- [Theorem 7.32 · Size-biased field by replacement along the path](../results/DirectedPolymer.sizeBiasedDisorderMeasure_spine_representation.md) · Changes of measure and coarse graining

### The second-moment boundary and the weak-disorder threshold

- [Theorem 5.44 · The second-moment threshold is at most the weak-disorder threshold](../results/DirectedPolymer.l2CriticalInverseTemperature_le_criticalInverseTemperature.md) · Free energy and critical points
- [Theorem 10.3 · Weak disorder up to the second-moment boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.md) · Collision and entropy criteria

### Further reading

- [Theorem 10.2 · Entropy criterion for strong disorder](../results/DirectedPolymer.strongDisorder_of_incrementEntropy_lt_klDiv.md) · Collision and entropy criteria
