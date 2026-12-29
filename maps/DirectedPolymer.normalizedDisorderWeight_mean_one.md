# Theorem 1.58 · Mean of a normalized site weight — dependency map

[Interactive map](DirectedPolymer.normalizedDisorderWeight_mean_one.html) · [Dependency data](DirectedPolymer.normalizedDisorderWeight_mean_one.json) · [Theorem 1.58 · Mean of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_mean_one.md)

## Using the theorem

```lean
import DirectedPolymer.RandomEnvironment
#check DirectedPolymer.normalizedDisorderWeight_mean_one
```

One import loads the prerequisites. Let ω have law ν and assume the exponential moment is finite at β.

The normalized site weight is integrable and has expectation one.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“The normalized weight has mean one” uses “A normalized site weight”.

“The normalized weight has mean one” uses “Annealed free energy”.

## All indexed dependencies (2)

### Named in the type

- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)
- [Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · definition · `DirectedPolymer.annealedFreeEnergy` · [map](DirectedPolymer.annealedFreeEnergy.md)

## Used by (44)

### Second moments and convergence

- [Theorem 4.33 · Finite-volume free energy and predictive overlap](../results/DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds.md) · theorem · `DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds` · [map](DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds.md)
- [Theorem 4.34 · Uniform bounds on free energy via predictive overlap](../results/DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds_on_Icc.md) · theorem · `DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds_on_Icc` · [map](DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds_on_Icc.md)

### Visits and overlap

- [Theorem 6.5 · Strong disorder and almost sure divergence of the endpoint overlap series](../results/DirectedPolymer.strongDisorder_iff_not_summable_endpointOverlap.md) · theorem · `DirectedPolymer.strongDisorder_iff_not_summable_endpointOverlap` · [map](DirectedPolymer.strongDisorder_iff_not_summable_endpointOverlap.md)
- [Theorem 6.4 · Almost sure summability of endpoint and predictive overlaps on the event W∞ > 0](../results/DirectedPolymer.summable_endpointOverlap_of_positive_partitionFunction_limit_ae.md) · theorem · `DirectedPolymer.summable_endpointOverlap_of_positive_partitionFunction_limit_ae` · [map](DirectedPolymer.summable_endpointOverlap_of_positive_partitionFunction_limit_ae.md)
- [Theorem 6.6 · Cumulative predictive overlap and the negative logarithm of Wₙ](../results/DirectedPolymer.neg_log_normalizedPointToPlane_eventually_comparable_to_predictiveEndpointOverlap.md) · theorem · `DirectedPolymer.neg_log_normalizedPointToPlane_eventually_comparable_to_predictiveEndpointOverlap` · [map](DirectedPolymer.neg_log_normalizedPointToPlane_eventually_comparable_to_predictiveEndpointOverlap.md)

### Collision and entropy criteria

- [Theorem 10.7 · Collision criterion for vanishing critical inverse temperatures](../results/DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top.md) · theorem · `DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top` · [map](DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top.md)
- [Theorem 10.1 · Recurrent collisions imply strong disorder for nonconstant disorder and admissible β ≠ 0](../results/DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top.md) · theorem · `DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top` · [map](DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top.md)
- [Theorem 10.6 · Simultaneous vanishing of the two critical inverse temperatures](../results/DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero.md) · theorem · `DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero` · [map](DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero.md)

### Crossings and moments in weak disorder

- [Theorem 12.2 · Weak disorder criterion via a uniform negative moment bound](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.md) · theorem · `DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound` · [map](DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.md)
- [Theorem 12.1 · Weak disorder criterion via a uniform moment bound of order 1 < p < 2](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md) · theorem · `DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound` · [map](DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md)

### Spatial covariance and meetings of two paths

- [Theorem 13.24 · Logarithmic bound on the conditional mean meeting count over all durations](../results/DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le.md) · theorem · `DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le` · [map](DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le.md)
- [Theorem 13.28 · Convergence in Lʳ of the conditional mean meeting count for every r > 0](../results/DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one.md) · theorem · `DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one` · [map](DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one.md)
- [Theorem 13.27 · Exponential tail of the maximal conditional mean meeting count](../results/DirectedPolymer.measure_iSup_expected_collision_count_ge_le.md) · theorem · `DirectedPolymer.measure_iSup_expected_collision_count_ge_le` · [map](DirectedPolymer.measure_iSup_expected_collision_count_ge_le.md)
- [Theorem 13.23 · Uniform exponential moments of the meeting count and its conditional mean](../results/DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap.md) · theorem · `DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap` · [map](DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap.md)

### Delocalization and removal of a layer

- [Theorem 14.4 · Weighted bound on the largest visit probability](../results/DirectedPolymer.integral_normalizedPointToPlane_mul_sup_polymerVisitProbability_le.md) · theorem · `DirectedPolymer.integral_normalizedPointToPlane_mul_sup_polymerVisitProbability_le` · [map](DirectedPolymer.integral_normalizedPointToPlane_mul_sup_polymerVisitProbability_le.md)
- [Theorem 14.13 · Logarithmic loss of a weighted mean](../results/DirectedPolymer.weightedMean_neg_log_expectation_le_expected_overlap_on_Icc.md) · theorem · `DirectedPolymer.weightedMean_neg_log_expectation_le_expected_overlap_on_Icc` · [map](DirectedPolymer.weightedMean_neg_log_expectation_le_expected_overlap_on_Icc.md)
- [Theorem 14.15 · Finite-volume free energy bound via overlaps at successive durations](../results/DirectedPolymer.neg_normalizedFiniteFreeEnergy_le_average_expected_full_path_overlap_on_Icc.md) · theorem · `DirectedPolymer.neg_normalizedFiniteFreeEnergy_le_average_expected_full_path_overlap_on_Icc` · [map](DirectedPolymer.neg_normalizedFiniteFreeEnergy_le_average_expected_full_path_overlap_on_Icc.md)
- [Theorem 14.3 · Average endpoint overlap criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap` · [map](DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap.md)
- [Theorem 14.14 · One-layer loss and the overlap at that time](../results/DirectedPolymer.expected_log_partitionFunction_increment_le_expected_overlap_on_Icc.md) · theorem · `DirectedPolymer.expected_log_partitionFunction_increment_le_expected_overlap_on_Icc` · [map](DirectedPolymer.expected_log_partitionFunction_increment_le_expected_overlap_on_Icc.md)
- [Theorem 14.6 · Vanishing expected full-path overlap in weak disorder](../results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_weakDisorder.md) · theorem · `DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_weakDisorder` · [map](DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_weakDisorder.md)
- [Theorem 14.2 · Vanishing mean maximal overlap on macroscopic intervals in weak disorder](../results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_weakDisorder.md) · theorem · `DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_weakDisorder` · [map](DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_weakDisorder.md)
- [Theorem 14.1 · Delocalization in weak disorder via the expected supremum of visit probabilities](../results/DirectedPolymer.tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder.md) · theorem · `DirectedPolymer.tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder` · [map](DirectedPolymer.tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder.md)
- [Theorem 14.7 · Vanishing mean overlap below the critical inverse temperature](../results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_lt_criticalInverseTemperature.md) · theorem · `DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_lt_criticalInverseTemperature` · [map](DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_lt_criticalInverseTemperature.md)
- [Theorem 14.8 · Vanishing mean maximal overlap on macroscopic intervals for 0 < β < β_c](../results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_lt_criticalInverseTemperature.md) · theorem · `DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_lt_criticalInverseTemperature` · [map](DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_lt_criticalInverseTemperature.md)
- [Theorem 14.5 · Vanishing expected supremum of single-time overlap over terminal times in weak disorder with nonconstant normalized weights](../results/DirectedPolymer.tendsto_expected_sup_single_time_overlap_zero_of_weakDisorder.md) · theorem · `DirectedPolymer.tendsto_expected_sup_single_time_overlap_zero_of_weakDisorder` · [map](DirectedPolymer.tendsto_expected_sup_single_time_overlap_zero_of_weakDisorder.md)

### Invariance principles and Brownian motion

- [Theorem 17.32 · Brownian limit with vanishing mean of the maximal error over terminal times](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup.md) · theorem · `DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup` · [map](DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup.md)
- [Theorem 17.39 · Almost sure Brownian limit of infinite-volume polymer laws for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · theorem · `DirectedPolymer.simpleSymmetric_ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment` · [map](DirectedPolymer.simpleSymmetric_ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)
- [Theorem 17.38 · Almost sure Brownian limit of finite-volume polymer laws for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · theorem · `DirectedPolymer.simpleSymmetric_ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment` · [map](DirectedPolymer.simpleSymmetric_ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)
- [Theorem 17.34 · Almost sure Brownian limit of finite-volume polymer laws under a polynomial L¹ rate for Wₙ](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_rate.md) · theorem · `DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_rate` · [map](DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_rate.md)
- [Theorem 17.3 · Almost sure Brownian limit of finite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · theorem · `DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment` · [map](DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)
- [Theorem 17.37 · Almost sure Brownian limit of infinite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · theorem · `DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment` · [map](DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)
- [Theorem 17.33 · Almost sure decay of the error in polymer expectations under summability assumptions](../results/DirectedPolymer.ae_polymerExpectation_sub_referenceWalk_of_summable.md) · theorem · `DirectedPolymer.ae_polymerExpectation_sub_referenceWalk_of_summable` · [map](DirectedPolymer.ae_polymerExpectation_sub_referenceWalk_of_summable.md)
- [Theorem 17.1 · Finite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit.md) · theorem · `DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit` · [map](DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit.md)
- [Theorem 17.2 · Infinite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md) · theorem · `DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit` · [map](DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md)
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
