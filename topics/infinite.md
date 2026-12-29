# Infinite-volume polymer measures

Construct an infinite path from consistent probabilities of finite initial segments. Distinguish fixing the segment from fixing the length of its continuation.

[Compare with the literature](../comparisons.html#topic-16) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Read in a browser](infinite.html)

## Transition laws and initial segments

[Definition 16.4 · Lower limit of the normalized partition function from a general start](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom
```

[Definition 16.5 · Infinite-volume initial segment probabilities](../results/DirectedPolymer.infiniteVolumePolymerPrefixProbability.md) · [JSON](../results/DirectedPolymer.infiniteVolumePolymerPrefixProbability.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.infiniteVolumePolymerPrefixProbability
```

[Definition 16.6 · Infinite-volume transition probabilities](../results/DirectedPolymer.infiniteVolumePolymerTransitionProbability.md) · [JSON](../results/DirectedPolymer.infiniteVolumePolymerTransitionProbability.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.infiniteVolumePolymerTransitionProbability
```

[Definition 16.7 · Finite-volume initial segment probabilities](../results/DirectedPolymer.polymerPrefixProbability.md) · [JSON](../results/DirectedPolymer.polymerPrefixProbability.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.polymerPrefixProbability
```

[Theorem 16.8 · Decomposition of the limiting partition function at an intermediate time](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom_restart.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom_restart.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom_restart
```

[Theorem 16.9 · One-step transitions in infinite volume](../results/DirectedPolymer.infiniteVolumePolymerTransitionProbability_one_step_and_sum.md) · [JSON](../results/DirectedPolymer.infiniteVolumePolymerTransitionProbability_one_step_and_sum.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.infiniteVolumePolymerTransitionProbability_one_step_and_sum
```

[Theorem 16.10 · Composition of infinite-volume transitions](../results/DirectedPolymer.infiniteVolumePolymerTransitionProbability_chapmanKolmogorov.md) · [JSON](../results/DirectedPolymer.infiniteVolumePolymerTransitionProbability_chapmanKolmogorov.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.infiniteVolumePolymerTransitionProbability_chapmanKolmogorov
```

[Theorem 16.11 · Consistency of infinite-volume initial segment probabilities](../results/DirectedPolymer.infiniteVolumePolymerPrefixProbability_consistent.md) · [JSON](../results/DirectedPolymer.infiniteVolumePolymerPrefixProbability_consistent.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.infiniteVolumePolymerPrefixProbability_consistent
```

[Theorem 16.12 · Finite-volume initial segment probability as a partition function ratio](../results/DirectedPolymer.polymerPrefixProbability_eq_partition_function_ratio.md) · [JSON](../results/DirectedPolymer.polymerPrefixProbability_eq_partition_function_ratio.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.polymerPrefixProbability_eq_partition_function_ratio
```

[Theorem 16.1 · Existence of the infinite-volume polymer measure](../results/DirectedPolymer.exists_infiniteVolumePolymerMeasure.md) · [JSON](../results/DirectedPolymer.exists_infiniteVolumePolymerMeasure.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.exists_infiniteVolumePolymerMeasure
```

## Convergence and its uniformity

[Theorem 16.2 · Almost sure convergence in total variation on each fixed initial segment](../results/DirectedPolymer.ae_tendsto_polymerPrefixProbability_totalVariation.md) · [JSON](../results/DirectedPolymer.ae_tendsto_polymerPrefixProbability_totalVariation.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.ae_tendsto_polymerPrefixProbability_totalVariation
```

[Theorem 16.3 · Convergence in mean in total variation, uniformly over initial segment lengths](../results/DirectedPolymer.polymerPrefixProbability_totalVariation_uniform.md) · [JSON](../results/DirectedPolymer.polymerPrefixProbability_totalVariation_uniform.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.polymerPrefixProbability_totalVariation_uniform
```

[Theorem 16.13 · Almost sure convergence of visit probabilities at a fixed time](../results/DirectedPolymer.ae_tendsto_polymerVisitProbability_totalVariation.md) · [JSON](../results/DirectedPolymer.ae_tendsto_polymerVisitProbability_totalVariation.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.ae_tendsto_polymerVisitProbability_totalVariation
```

## Infinite paths and late meetings

[Theorem 16.14 · Almost sure convergence to the infinite-volume conditional mean meeting count](../results/DirectedPolymer.ae_tendsto_expected_collision_count_infiniteVolume.md) · [JSON](../results/DirectedPolymer.ae_tendsto_expected_collision_count_infiniteVolume.json)

```lean
import DirectedPolymer.Frozen.InfiniteVolume.B1
#check DirectedPolymer.ae_tendsto_expected_collision_count_infiniteVolume
```

[Theorem 16.15 · Uniform weighted bound on late meetings](../results/DirectedPolymer.weighted_expected_collision_count_tail_iSup.md) · [JSON](../results/DirectedPolymer.weighted_expected_collision_count_tail_iSup.json)

```lean
import DirectedPolymer.Frozen.InfiniteVolume.C1
#check DirectedPolymer.weighted_expected_collision_count_tail_iSup
```

[Theorem 16.16 · Weighted mean number of meetings in infinite volume](../results/DirectedPolymer.weighted_expected_collision_count_infiniteVolume.md) · [JSON](../results/DirectedPolymer.weighted_expected_collision_count_infiniteVolume.json)

```lean
import DirectedPolymer.Frozen.InfiniteVolume.C2
#check DirectedPolymer.weighted_expected_collision_count_infiniteVolume
```

[Theorem 16.17 · Tail bound on the maximal conditional mean number of late meetings](../results/DirectedPolymer.measure_iSup_expected_collision_count_tail_ge_le.md) · [JSON](../results/DirectedPolymer.measure_iSup_expected_collision_count_tail_ge_le.json)

```lean
import DirectedPolymer.Frozen.InfiniteVolume.C3
#check DirectedPolymer.measure_iSup_expected_collision_count_tail_ge_le
```

[Theorem 16.18 · Vanishing conditional mean of late meetings uniformly over terminal times](../results/DirectedPolymer.ae_tendsto_iSup_expected_collision_count_tail_zero.md) · [JSON](../results/DirectedPolymer.ae_tendsto_iSup_expected_collision_count_tail_zero.json)

```lean
import DirectedPolymer.Frozen.InfiniteVolume.C4
#check DirectedPolymer.ae_tendsto_iSup_expected_collision_count_tail_zero
```

[Theorem 16.19 · Almost sure convergence of visit probabilities in ℓ² over times and sites](../results/DirectedPolymer.ae_tendsto_polymerVisitProbability_sum_squared_error_zero.md) · [JSON](../results/DirectedPolymer.ae_tendsto_polymerVisitProbability_sum_squared_error_zero.json)

```lean
import DirectedPolymer.Frozen.InfiniteVolume.C5
#check DirectedPolymer.ae_tendsto_polymerVisitProbability_sum_squared_error_zero
```

## Related results from other topics

Each entry keeps its original number. Follow a title to read the assumptions and the full statement.

### Limits of partition functions

- [Definition 3.21 · Lower limit of the normalized partition functions](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit.md) · Martingales and disorder phases
- [Theorem 3.22 · Almost sure convergence of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit.md) · Martingales and disorder phases

### Infinite-volume scaling limits

- [Theorem 17.2 · Infinite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.16 · Transfer of convergence in law from the walk to infinite-volume polymer measures](../results/DirectedPolymer.infiniteVolumePolymerExpectation_tendsto_of_referenceWalk.md) · Invariance principles and Brownian motion
- [Theorem 17.18 · Infinite-volume path limit at a general spatial scale](../results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_tendsto.md) · Invariance principles and Brownian motion
- [Theorem 17.29 · Brownian limit of infinite-volume polymer laws for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 17.35 · Almost sure Brownian limit of infinite-volume polymer laws under a polynomial L¹ rate for Wₙ](../results/DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_rate.md) · Invariance principles and Brownian motion
- [Theorem 17.37 · Almost sure Brownian limit of infinite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · Invariance principles and Brownian motion
- [Theorem 17.39 · Almost sure Brownian limit of infinite-volume polymer laws for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · Invariance principles and Brownian motion

### Further reading

- [Theorem 17.1 · Finite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit.md) · Invariance principles and Brownian motion
- [Theorem 13.28 · Convergence in Lʳ of the conditional mean meeting count for every r > 0](../results/DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one.md) · Spatial covariance and meetings of two paths
