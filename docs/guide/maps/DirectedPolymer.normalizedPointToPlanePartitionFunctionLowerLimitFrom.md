# Definition 16.4 · Lower limit of the normalized partition function from a general start — dependency map

[Interactive map](DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom.html) · [Dependency data](DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom.json) · [Definition 16.4 · Lower limit of the normalized partition function from a general start](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom.md)

## Using the definition

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom
```

One import loads the prerequisites. Use a fixed environment, the step law, the disorder law and an admissible β.

Start at site x at time m. Shift the environment by m time steps and take the lower limit of the normalized point-to-plane partition function as the duration tends to infinity. This defines W_(m,∞)(x) for every environment.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Lower limit of the normalized partition function from a general start” uses “Lower limit of the normalized partition functions”.

“Lower limit of the normalized partition function from a general start” uses “Space and time shifts of the environment”.

“Lower limit of the normalized partition functions” uses “Normalized partition function with a free endpoint”.

“Space and time shifts of the environment” uses “Sites in the integer lattice”.

## All indexed dependencies (12)

### Named in the type

- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Additional ingredients in the construction

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.14 · Gibbs weight at a single site](../results/DirectedPolymer.gibbsFactor.md) · definition · `DirectedPolymer.gibbsFactor` · [map](DirectedPolymer.gibbsFactor.md)
- [Definition 3.21 · Lower limit of the normalized partition functions](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit.md)
- [Definition 1.55 · Normalized partition function with a fixed endpoint](../results/DirectedPolymer.normalizedPointToPointPartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPointPartitionFunction` · [map](DirectedPolymer.normalizedPointToPointPartitionFunction.md)
- [Definition 1.3 · Normalized partition function with a free endpoint](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction.md)
- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 3.12 · Space and time shifts of the environment](../results/DirectedPolymer.environmentShift.md) · definition · `DirectedPolymer.environmentShift` · [map](DirectedPolymer.environmentShift.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

## Used by (37)

### Infinite-volume polymer measures

- [Theorem 16.15 · Uniform weighted bound on late meetings](../results/DirectedPolymer.weighted_expected_collision_count_tail_iSup.md) · theorem · `DirectedPolymer.weighted_expected_collision_count_tail_iSup` · [map](DirectedPolymer.weighted_expected_collision_count_tail_iSup.md)
- [Theorem 16.2 · Almost sure convergence in total variation on each fixed initial segment](../results/DirectedPolymer.ae_tendsto_polymerPrefixProbability_totalVariation.md) · theorem · `DirectedPolymer.ae_tendsto_polymerPrefixProbability_totalVariation` · [map](DirectedPolymer.ae_tendsto_polymerPrefixProbability_totalVariation.md)
- [Theorem 16.10 · Composition of infinite-volume transitions](../results/DirectedPolymer.infiniteVolumePolymerTransitionProbability_chapmanKolmogorov.md) · theorem · `DirectedPolymer.infiniteVolumePolymerTransitionProbability_chapmanKolmogorov` · [map](DirectedPolymer.infiniteVolumePolymerTransitionProbability_chapmanKolmogorov.md)
- [Theorem 16.11 · Consistency of infinite-volume initial segment probabilities](../results/DirectedPolymer.infiniteVolumePolymerPrefixProbability_consistent.md) · theorem · `DirectedPolymer.infiniteVolumePolymerPrefixProbability_consistent` · [map](DirectedPolymer.infiniteVolumePolymerPrefixProbability_consistent.md)
- [Theorem 16.17 · Tail bound on the maximal conditional mean number of late meetings](../results/DirectedPolymer.measure_iSup_expected_collision_count_tail_ge_le.md) · theorem · `DirectedPolymer.measure_iSup_expected_collision_count_tail_ge_le` · [map](DirectedPolymer.measure_iSup_expected_collision_count_tail_ge_le.md)
- [Theorem 16.13 · Almost sure convergence of visit probabilities at a fixed time](../results/DirectedPolymer.ae_tendsto_polymerVisitProbability_totalVariation.md) · theorem · `DirectedPolymer.ae_tendsto_polymerVisitProbability_totalVariation` · [map](DirectedPolymer.ae_tendsto_polymerVisitProbability_totalVariation.md)
- [Theorem 16.14 · Almost sure convergence to the infinite-volume conditional mean meeting count](../results/DirectedPolymer.ae_tendsto_expected_collision_count_infiniteVolume.md) · theorem · `DirectedPolymer.ae_tendsto_expected_collision_count_infiniteVolume` · [map](DirectedPolymer.ae_tendsto_expected_collision_count_infiniteVolume.md)
- [Theorem 16.8 · Decomposition of the limiting partition function at an intermediate time](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom_restart.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom_restart` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom_restart.md)
- [Theorem 16.1 · Existence of the infinite-volume polymer measure](../results/DirectedPolymer.exists_infiniteVolumePolymerMeasure.md) · theorem · `DirectedPolymer.exists_infiniteVolumePolymerMeasure` · [map](DirectedPolymer.exists_infiniteVolumePolymerMeasure.md)
- [Definition 16.5 · Infinite-volume initial segment probabilities](../results/DirectedPolymer.infiniteVolumePolymerPrefixProbability.md) · definition · `DirectedPolymer.infiniteVolumePolymerPrefixProbability` · [map](DirectedPolymer.infiniteVolumePolymerPrefixProbability.md)
- [Definition 16.6 · Infinite-volume transition probabilities](../results/DirectedPolymer.infiniteVolumePolymerTransitionProbability.md) · definition · `DirectedPolymer.infiniteVolumePolymerTransitionProbability` · [map](DirectedPolymer.infiniteVolumePolymerTransitionProbability.md)
- [Theorem 16.18 · Vanishing conditional mean of late meetings uniformly over terminal times](../results/DirectedPolymer.ae_tendsto_iSup_expected_collision_count_tail_zero.md) · theorem · `DirectedPolymer.ae_tendsto_iSup_expected_collision_count_tail_zero` · [map](DirectedPolymer.ae_tendsto_iSup_expected_collision_count_tail_zero.md)
- [Theorem 16.9 · One-step transitions in infinite volume](../results/DirectedPolymer.infiniteVolumePolymerTransitionProbability_one_step_and_sum.md) · theorem · `DirectedPolymer.infiniteVolumePolymerTransitionProbability_one_step_and_sum` · [map](DirectedPolymer.infiniteVolumePolymerTransitionProbability_one_step_and_sum.md)
- [Theorem 16.19 · Almost sure convergence of visit probabilities in ℓ² over times and sites](../results/DirectedPolymer.ae_tendsto_polymerVisitProbability_sum_squared_error_zero.md) · theorem · `DirectedPolymer.ae_tendsto_polymerVisitProbability_sum_squared_error_zero` · [map](DirectedPolymer.ae_tendsto_polymerVisitProbability_sum_squared_error_zero.md)
- [Theorem 16.16 · Weighted mean number of meetings in infinite volume](../results/DirectedPolymer.weighted_expected_collision_count_infiniteVolume.md) · theorem · `DirectedPolymer.weighted_expected_collision_count_infiniteVolume` · [map](DirectedPolymer.weighted_expected_collision_count_infiniteVolume.md)
- [Theorem 16.3 · Convergence in mean in total variation, uniformly over initial segment lengths](../results/DirectedPolymer.polymerPrefixProbability_totalVariation_uniform.md) · theorem · `DirectedPolymer.polymerPrefixProbability_totalVariation_uniform` · [map](DirectedPolymer.polymerPrefixProbability_totalVariation_uniform.md)

### Invariance principles and Brownian motion

- [Theorem 17.32 · Brownian limit with vanishing mean of the maximal error over terminal times](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup.md) · theorem · `DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup` · [map](DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup.md)
- [Theorem 17.36 · Rate of convergence in mean of Wₙ in the L² regime](../results/DirectedPolymer.normalizedPointToPlane_mean_abs_error_le_of_second_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlane_mean_abs_error_le_of_second_moment` · [map](DirectedPolymer.normalizedPointToPlane_mean_abs_error_le_of_second_moment.md)
- [Theorem 17.39 · Almost sure Brownian limit of infinite-volume polymer laws for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · theorem · `DirectedPolymer.simpleSymmetric_ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment` · [map](DirectedPolymer.simpleSymmetric_ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)
- [Theorem 17.38 · Almost sure Brownian limit of finite-volume polymer laws for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · theorem · `DirectedPolymer.simpleSymmetric_ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment` · [map](DirectedPolymer.simpleSymmetric_ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)
- [Theorem 17.34 · Almost sure Brownian limit of finite-volume polymer laws under a polynomial L¹ rate for Wₙ](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_rate.md) · theorem · `DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_rate` · [map](DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_rate.md)
- [Theorem 17.3 · Almost sure Brownian limit of finite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · theorem · `DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment` · [map](DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)
- [Theorem 17.37 · Almost sure Brownian limit of infinite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · theorem · `DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment` · [map](DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)
- [Theorem 17.33 · Almost sure decay of the error in polymer expectations under summability assumptions](../results/DirectedPolymer.ae_polymerExpectation_sub_referenceWalk_of_summable.md) · theorem · `DirectedPolymer.ae_polymerExpectation_sub_referenceWalk_of_summable` · [map](DirectedPolymer.ae_polymerExpectation_sub_referenceWalk_of_summable.md)
- [Theorem 17.1 · Finite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit.md) · theorem · `DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit` · [map](DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit.md)
- [Theorem 17.2 · Infinite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md) · theorem · `DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit` · [map](DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md)
- [Theorem 17.11 · Probabilities of initial segments under the finite-volume polymer law](../results/DirectedPolymer.weightedPathExpectation_one_and_polymerExpectation_cylinder.md) · theorem · `DirectedPolymer.weightedPathExpectation_one_and_polymerExpectation_cylinder` · [map](DirectedPolymer.weightedPathExpectation_one_and_polymerExpectation_cylinder.md)
- [Theorem 17.17 · Finite-volume path limit at a general spatial scale](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_tendsto.md) · theorem · `DirectedPolymer.polymerExpectation_rescaledWalkPath_tendsto` · [map](DirectedPolymer.polymerExpectation_rescaledWalkPath_tendsto.md)
- [Theorem 17.28 · Brownian limit of finite-volume polymer laws for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_polymerExpectation_rescaledWalkPath_brownian_limit.md) · theorem · `DirectedPolymer.simpleSymmetric_polymerExpectation_rescaledWalkPath_brownian_limit` · [map](DirectedPolymer.simpleSymmetric_polymerExpectation_rescaledWalkPath_brownian_limit.md)
- [Theorem 17.13 · Uniform comparison with the reference walk for future increments](../results/DirectedPolymer.polymerExpectation_future_increments_uniform.md) · theorem · `DirectedPolymer.polymerExpectation_future_increments_uniform` · [map](DirectedPolymer.polymerExpectation_future_increments_uniform.md)
- [Theorem 17.18 · Infinite-volume path limit at a general spatial scale](../results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_tendsto.md) · theorem · `DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_tendsto` · [map](DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_tendsto.md)
- [Theorem 17.29 · Brownian limit of infinite-volume polymer laws for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md) · theorem · `DirectedPolymer.simpleSymmetric_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit` · [map](DirectedPolymer.simpleSymmetric_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md)
- [Theorem 17.35 · Almost sure Brownian limit of infinite-volume polymer laws under a polynomial L¹ rate for Wₙ](../results/DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_rate.md) · theorem · `DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_rate` · [map](DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_rate.md)
- [Theorem 17.31 · Vanishing expected supremum of the error in polymer expectations under weak disorder for bounded functions asymptotically insensitive in mean to initial increments](../results/DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_mean_sup.md) · theorem · `DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_mean_sup` · [map](DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_mean_sup.md)
- [Theorem 17.15 · Transfer of convergence in law from the walk to finite-volume polymer measures](../results/DirectedPolymer.polymerExpectation_tendsto_of_referenceWalk.md) · theorem · `DirectedPolymer.polymerExpectation_tendsto_of_referenceWalk` · [map](DirectedPolymer.polymerExpectation_tendsto_of_referenceWalk.md)
- [Theorem 17.16 · Transfer of convergence in law from the walk to infinite-volume polymer measures](../results/DirectedPolymer.infiniteVolumePolymerExpectation_tendsto_of_referenceWalk.md) · theorem · `DirectedPolymer.infiniteVolumePolymerExpectation_tendsto_of_referenceWalk` · [map](DirectedPolymer.infiniteVolumePolymerExpectation_tendsto_of_referenceWalk.md)
- [Theorem 17.14 · Comparison of polymer and random walk expectations for functions insensitive to changes in the initial increments](../results/DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_uniform.md) · theorem · `DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_uniform` · [map](DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_uniform.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
