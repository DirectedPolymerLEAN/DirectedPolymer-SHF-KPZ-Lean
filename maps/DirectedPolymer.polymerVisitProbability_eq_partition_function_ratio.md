# Theorem 5.15 · Visit probability from two partition functions — dependency map

[Interactive map](DirectedPolymer.polymerVisitProbability_eq_partition_function_ratio.html) · [Dependency data](DirectedPolymer.polymerVisitProbability_eq_partition_function_ratio.json) · [Theorem 5.15 · Visit probability from two partition functions](../results/DirectedPolymer.polymerVisitProbability_eq_partition_function_ratio.md)

## Using the theorem

```lean
import DirectedPolymer.FiniteVolume.Overlaps
#check DirectedPolymer.polymerVisitProbability_eq_partition_function_ratio
```

One import loads the prerequisites. Keep a fixed field of positive weights and a finite free partition function from m to N. Observe the inclusive interval from a through b with m ≤ a ≤ b ≤ N.

For a visit to y at time k, multiply the point-to-point partition function up to the visit by the point-to-plane partition function from that visit to N. Divide by the full point-to-plane partition function. The formula includes k = m and k = N.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Visit probability from a cut at the visit” uses “Visiting a site at a specified time”.

“Visiting a site at a specified time” uses “The polymer law on paths”.

## All indexed dependencies (12)

### Named in the type

- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 5.11 · Polymer visit probability](../results/DirectedPolymer.polymerVisitProbability.md) · definition · `DirectedPolymer.polymerVisitProbability` · [map](DirectedPolymer.polymerVisitProbability.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Theorem 1.12 · Positivity of the point-to-plane partition function](../results/DirectedPolymer.pointToPlanePartitionFunction_pos.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_pos` · [map](DirectedPolymer.pointToPlanePartitionFunction_pos.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum` · [map](DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)
- [Definition 1.13 · Polymer measure on paths](../results/DirectedPolymer.polymerMeasure.md) · definition · `DirectedPolymer.polymerMeasure` · [map](DirectedPolymer.polymerMeasure.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

## Used by (40)

### Second moments and convergence

- [Theorem 4.33 · Finite-volume free energy and predictive overlap](../results/DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds.md) · theorem · `DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds` · [map](DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds.md)
- [Theorem 4.34 · Uniform bounds on free energy via predictive overlap](../results/DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds_on_Icc.md) · theorem · `DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds_on_Icc` · [map](DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds_on_Icc.md)
- [Theorem 4.30 · Partition function ratio after adding one layer](../results/DirectedPolymer.normalizedPointToPlane_ratio_eq_predictive_weighted_mean.md) · theorem · `DirectedPolymer.normalizedPointToPlane_ratio_eq_predictive_weighted_mean` · [map](DirectedPolymer.normalizedPointToPlane_ratio_eq_predictive_weighted_mean.md)

### Visits and overlap

- [Theorem 6.5 · Strong disorder and almost sure divergence of the endpoint overlap series](../results/DirectedPolymer.strongDisorder_iff_not_summable_endpointOverlap.md) · theorem · `DirectedPolymer.strongDisorder_iff_not_summable_endpointOverlap` · [map](DirectedPolymer.strongDisorder_iff_not_summable_endpointOverlap.md)
- [Theorem 6.4 · Almost sure summability of endpoint and predictive overlaps on the event W∞ > 0](../results/DirectedPolymer.summable_endpointOverlap_of_positive_partitionFunction_limit_ae.md) · theorem · `DirectedPolymer.summable_endpointOverlap_of_positive_partitionFunction_limit_ae` · [map](DirectedPolymer.summable_endpointOverlap_of_positive_partitionFunction_limit_ae.md)
- [Theorem 6.6 · Cumulative predictive overlap and the negative logarithm of Wₙ](../results/DirectedPolymer.neg_log_normalizedPointToPlane_eventually_comparable_to_predictiveEndpointOverlap.md) · theorem · `DirectedPolymer.neg_log_normalizedPointToPlane_eventually_comparable_to_predictiveEndpointOverlap` · [map](DirectedPolymer.neg_log_normalizedPointToPlane_eventually_comparable_to_predictiveEndpointOverlap.md)

### Crossings and moments in weak disorder

- [Theorem 12.2 · Weak disorder criterion via a uniform negative moment bound](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.md) · theorem · `DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound` · [map](DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.md)
- [Theorem 12.1 · Weak disorder criterion via a uniform moment bound of order 1 < p < 2](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md) · theorem · `DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound` · [map](DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md)

### Spatial covariance and meetings of two paths

- [Theorem 13.19 · Lower bound on the expected full-path overlap](../results/DirectedPolymer.expected_full_path_overlap_ge_of_finite_second_moment.md) · theorem · `DirectedPolymer.expected_full_path_overlap_ge_of_finite_second_moment` · [map](DirectedPolymer.expected_full_path_overlap_ge_of_finite_second_moment.md)
- [Theorem 13.24 · Logarithmic bound on the conditional mean meeting count over all durations](../results/DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le.md) · theorem · `DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le` · [map](DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le.md)
- [Theorem 13.21 · Uniform bound on minus the expected logarithm of the normalized partition function](../results/DirectedPolymer.neg_expected_log_normalizedPointToPlane_le_of_variance_mul_green_lt_one.md) · theorem · `DirectedPolymer.neg_expected_log_normalizedPointToPlane_le_of_variance_mul_green_lt_one` · [map](DirectedPolymer.neg_expected_log_normalizedPointToPlane_le_of_variance_mul_green_lt_one.md)
- [Theorem 13.25 · Almost sure convergence of the conditional mean meeting count](../results/DirectedPolymer.ae_tendsto_expected_collision_count_of_variance_mul_green_lt_one.md) · theorem · `DirectedPolymer.ae_tendsto_expected_collision_count_of_variance_mul_green_lt_one` · [map](DirectedPolymer.ae_tendsto_expected_collision_count_of_variance_mul_green_lt_one.md)
- [Theorem 13.26 · Almost sure boundedness of the conditional mean meeting counts](../results/DirectedPolymer.ae_iSup_expected_collision_count_lt_top_of_variance_mul_green_lt_one.md) · theorem · `DirectedPolymer.ae_iSup_expected_collision_count_lt_top_of_variance_mul_green_lt_one` · [map](DirectedPolymer.ae_iSup_expected_collision_count_lt_top_of_variance_mul_green_lt_one.md)
- [Theorem 13.28 · Convergence in Lʳ of the conditional mean meeting count for every r > 0](../results/DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one.md) · theorem · `DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one` · [map](DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one.md)
- [Theorem 13.22 · Explicit two-sided bounds on mean full-path overlap](../results/DirectedPolymer.expected_full_path_overlap_two_sided_of_variance_mul_green_lt_one.md) · theorem · `DirectedPolymer.expected_full_path_overlap_two_sided_of_variance_mul_green_lt_one` · [map](DirectedPolymer.expected_full_path_overlap_two_sided_of_variance_mul_green_lt_one.md)
- [Theorem 13.20 · Exponential collision and overlap bounds for Gaussian disorder](../results/DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian.md) · theorem · `DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian` · [map](DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian.md)
- [Theorem 13.27 · Exponential tail of the maximal conditional mean meeting count](../results/DirectedPolymer.measure_iSup_expected_collision_count_ge_le.md) · theorem · `DirectedPolymer.measure_iSup_expected_collision_count_ge_le` · [map](DirectedPolymer.measure_iSup_expected_collision_count_ge_le.md)
- [Theorem 13.18 · Mean overlap bound from a logarithmic moment](../results/DirectedPolymer.expected_full_path_overlap_le_of_log_moment.md) · theorem · `DirectedPolymer.expected_full_path_overlap_le_of_log_moment` · [map](DirectedPolymer.expected_full_path_overlap_le_of_log_moment.md)
- [Theorem 13.17 · Exponential collision bound from a negative moment](../results/DirectedPolymer.polymer_collision_exponential_moment_le_of_inverse_moment.md) · theorem · `DirectedPolymer.polymer_collision_exponential_moment_le_of_inverse_moment` · [map](DirectedPolymer.polymer_collision_exponential_moment_le_of_inverse_moment.md)
- [Theorem 13.3 · Expected full-path overlap of order 1/N for a polymer of length N](../results/DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds.md) · theorem · `DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds` · [map](DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds.md)
- [Theorem 13.23 · Uniform exponential moments of the meeting count and its conditional mean](../results/DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap.md) · theorem · `DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap` · [map](DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap.md)

### Delocalization and removal of a layer

- [Theorem 14.4 · Weighted bound on the largest visit probability](../results/DirectedPolymer.integral_normalizedPointToPlane_mul_sup_polymerVisitProbability_le.md) · theorem · `DirectedPolymer.integral_normalizedPointToPlane_mul_sup_polymerVisitProbability_le` · [map](DirectedPolymer.integral_normalizedPointToPlane_mul_sup_polymerVisitProbability_le.md)
- [Theorem 14.15 · Finite-volume free energy bound via overlaps at successive durations](../results/DirectedPolymer.neg_normalizedFiniteFreeEnergy_le_average_expected_full_path_overlap_on_Icc.md) · theorem · `DirectedPolymer.neg_normalizedFiniteFreeEnergy_le_average_expected_full_path_overlap_on_Icc` · [map](DirectedPolymer.neg_normalizedFiniteFreeEnergy_le_average_expected_full_path_overlap_on_Icc.md)
- [Theorem 14.3 · Average endpoint overlap criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap` · [map](DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap.md)
- [Theorem 14.14 · One-layer loss and the overlap at that time](../results/DirectedPolymer.expected_log_partitionFunction_increment_le_expected_overlap_on_Icc.md) · theorem · `DirectedPolymer.expected_log_partitionFunction_increment_le_expected_overlap_on_Icc` · [map](DirectedPolymer.expected_log_partitionFunction_increment_le_expected_overlap_on_Icc.md)
- [Theorem 14.10 · Predictive endpoint law after removing the last layer](../results/DirectedPolymer.polymerVisitProbability_without_terminal_layer_eq_predictiveEndpointProbability.md) · theorem · `DirectedPolymer.polymerVisitProbability_without_terminal_layer_eq_predictiveEndpointProbability` · [map](DirectedPolymer.polymerVisitProbability_without_terminal_layer_eq_predictiveEndpointProbability.md)
- [Theorem 14.9 · Visit probabilities after restoring a time layer](../results/DirectedPolymer.partitionFunction_ratio_and_polymerVisitProbability_restore_time_layer.md) · theorem · `DirectedPolymer.partitionFunction_ratio_and_polymerVisitProbability_restore_time_layer` · [map](DirectedPolymer.partitionFunction_ratio_and_polymerVisitProbability_restore_time_layer.md)
- [Theorem 14.6 · Vanishing expected full-path overlap in weak disorder](../results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_weakDisorder.md) · theorem · `DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_weakDisorder` · [map](DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_weakDisorder.md)
- [Theorem 14.2 · Vanishing mean maximal overlap on macroscopic intervals in weak disorder](../results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_weakDisorder.md) · theorem · `DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_weakDisorder` · [map](DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_weakDisorder.md)
- [Theorem 14.1 · Delocalization in weak disorder via the expected supremum of visit probabilities](../results/DirectedPolymer.tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder.md) · theorem · `DirectedPolymer.tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder` · [map](DirectedPolymer.tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder.md)
- [Theorem 14.7 · Vanishing mean overlap below the critical inverse temperature](../results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_lt_criticalInverseTemperature.md) · theorem · `DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_lt_criticalInverseTemperature` · [map](DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_lt_criticalInverseTemperature.md)
- [Theorem 14.8 · Vanishing mean maximal overlap on macroscopic intervals for 0 < β < β_c](../results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_lt_criticalInverseTemperature.md) · theorem · `DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_lt_criticalInverseTemperature` · [map](DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_lt_criticalInverseTemperature.md)
- [Theorem 14.5 · Vanishing expected supremum of single-time overlap over terminal times in weak disorder with nonconstant normalized weights](../results/DirectedPolymer.tendsto_expected_sup_single_time_overlap_zero_of_weakDisorder.md) · theorem · `DirectedPolymer.tendsto_expected_sup_single_time_overlap_zero_of_weakDisorder` · [map](DirectedPolymer.tendsto_expected_sup_single_time_overlap_zero_of_weakDisorder.md)

### Site weights, Gaussian disorder and concentration

- [Theorem 15.16 · Quadratic lower bound on −F_N in terms of mean overlap for Gaussian disorder](../results/DirectedPolymer.expected_full_path_overlap_sq_le_neg_normalizedFiniteFreeEnergy_gaussian.md) · theorem · `DirectedPolymer.expected_full_path_overlap_sq_le_neg_normalizedFiniteFreeEnergy_gaussian` · [map](DirectedPolymer.expected_full_path_overlap_sq_le_neg_normalizedFiniteFreeEnergy_gaussian.md)
- [Theorem 15.2 · Derivative of normalized finite-volume free energy in Gaussian disorder](../results/DirectedPolymer.hasDerivAt_normalizedFiniteFreeEnergy_gaussian.md) · theorem · `DirectedPolymer.hasDerivAt_normalizedFiniteFreeEnergy_gaussian` · [map](DirectedPolymer.hasDerivAt_normalizedFiniteFreeEnergy_gaussian.md)
- [Theorem 15.14 · Normalized finite-volume free energy as an overlap integral for Gaussian disorder](../results/DirectedPolymer.neg_normalizedFiniteFreeEnergy_eq_integral_overlap_gaussian.md) · theorem · `DirectedPolymer.neg_normalizedFiniteFreeEnergy_eq_integral_overlap_gaussian` · [map](DirectedPolymer.neg_normalizedFiniteFreeEnergy_eq_integral_overlap_gaussian.md)
- [Theorem 15.15 · Limiting mean overlap for Gaussian disorder when the normalized free energy is differentiable](../results/DirectedPolymer.tendsto_expected_full_path_overlap_of_differentiable_gaussian.md) · theorem · `DirectedPolymer.tendsto_expected_full_path_overlap_of_differentiable_gaussian` · [map](DirectedPolymer.tendsto_expected_full_path_overlap_of_differentiable_gaussian.md)
- [Theorem 15.18 · Vanishing mean maximal overlap on macroscopic intervals at zero normalized free energy for Gaussian disorder of positive variance and β ≠ 0](../results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian.md) · theorem · `DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian` · [map](DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian.md)
- [Theorem 15.17 · Vanishing mean overlap at zero normalized free energy for Gaussian disorder of positive variance and β ≠ 0](../results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian.md) · theorem · `DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian` · [map](DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian.md)

### Infinite-volume polymer measures

- [Theorem 16.14 · Almost sure convergence to the infinite-volume conditional mean meeting count](../results/DirectedPolymer.ae_tendsto_expected_collision_count_infiniteVolume.md) · theorem · `DirectedPolymer.ae_tendsto_expected_collision_count_infiniteVolume` · [map](DirectedPolymer.ae_tendsto_expected_collision_count_infiniteVolume.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
