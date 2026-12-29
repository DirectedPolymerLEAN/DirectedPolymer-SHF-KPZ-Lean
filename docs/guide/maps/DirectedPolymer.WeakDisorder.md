# Definition 3.1 · Weak disorder — dependency map

[Interactive map](DirectedPolymer.WeakDisorder.html) · [Dependency data](DirectedPolymer.WeakDisorder.json) · [Definition 3.1 · Weak disorder](../results/DirectedPolymer.WeakDisorder.md)

## Using the definition

```lean
import DirectedPolymer.DisorderPhases
#check DirectedPolymer.WeakDisorder
```

One import loads the prerequisites. Fix the walk, admissible β, field and starting site. The definition requires almost sure convergence under P.

From time zero and the chosen starting site, the normalized point-to-plane partition function converges almost surely to a finite strictly positive limit.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Weak disorder” uses “Normalized partition function with a free endpoint”.

“Normalized partition function with a free endpoint” uses “Normalized partition function with a fixed endpoint”.

## All indexed dependencies (10)

### Named in the type

- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Additional ingredients in the construction

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.14 · Gibbs weight at a single site](../results/DirectedPolymer.gibbsFactor.md) · definition · `DirectedPolymer.gibbsFactor` · [map](DirectedPolymer.gibbsFactor.md)
- [Definition 1.55 · Normalized partition function with a fixed endpoint](../results/DirectedPolymer.normalizedPointToPointPartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPointPartitionFunction` · [map](DirectedPolymer.normalizedPointToPointPartitionFunction.md)
- [Definition 1.3 · Normalized partition function with a free endpoint](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction.md)
- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

## Used by (87)

### Martingales and disorder phases

- [Definition 3.4 · Critical inverse temperature for weak disorder](../results/DirectedPolymer.criticalInverseTemperature.md) · definition · `DirectedPolymer.criticalInverseTemperature` · [map](DirectedPolymer.criticalInverseTemperature.md)
- [Theorem 3.20 · Invariance of the phase under shifts](../results/DirectedPolymer.disorderPhases_environmentShift.md) · theorem · `DirectedPolymer.disorderPhases_environmentShift` · [map](DirectedPolymer.disorderPhases_environmentShift.md)
- [Theorem 3.18 · Disorder phases from the lower limit of the normalized partition function](../results/DirectedPolymer.disorderPhases_iff_lowerLimit.md) · theorem · `DirectedPolymer.disorderPhases_iff_lowerLimit` · [map](DirectedPolymer.disorderPhases_iff_lowerLimit.md)
- [Theorem 3.7 · Reduction of both disorder phases to the origin in the product environment](../results/DirectedPolymer.disorderPhases_iff_canonical.md) · theorem · `DirectedPolymer.disorderPhases_iff_canonical` · [map](DirectedPolymer.disorderPhases_iff_canonical.md)
- [Theorem 3.11 · Strong disorder above the critical point](../results/DirectedPolymer.strongDisorder_of_criticalInverseTemperature_lt.md) · theorem · `DirectedPolymer.strongDisorder_of_criticalInverseTemperature_lt` · [map](DirectedPolymer.strongDisorder_of_criticalInverseTemperature_lt.md)
- [Theorem 3.10 · Strong disorder at higher inverse temperatures](../results/DirectedPolymer.strongDisorder_of_inverseTemperature_le.md) · theorem · `DirectedPolymer.strongDisorder_of_inverseTemperature_le` · [map](DirectedPolymer.strongDisorder_of_inverseTemperature_le.md)
- [Theorem 3.6 · Truncated mean criterion for strong disorder](../results/DirectedPolymer.strongDisorder_iff_tendsto_lintegral_min_one_zero.md) · theorem · `DirectedPolymer.strongDisorder_iff_tendsto_lintegral_min_one_zero` · [map](DirectedPolymer.strongDisorder_iff_tendsto_lintegral_min_one_zero.md)
- [Theorem 3.19 · Zero-one law for weak disorder](../results/DirectedPolymer.disorder_zero_one_law.md) · theorem · `DirectedPolymer.disorder_zero_one_law` · [map](DirectedPolymer.disorder_zero_one_law.md)
- [Theorem 3.2 · Uniform integrability criterion for weak disorder](../results/DirectedPolymer.disorderPhases_iff_uniformIntegrable.md) · theorem · `DirectedPolymer.disorderPhases_iff_uniformIntegrable` · [map](DirectedPolymer.disorderPhases_iff_uniformIntegrable.md)
- [Theorem 3.9 · Weak disorder at lower inverse temperatures](../results/DirectedPolymer.weakDisorder_of_inverseTemperature_le.md) · theorem · `DirectedPolymer.weakDisorder_of_inverseTemperature_le` · [map](DirectedPolymer.weakDisorder_of_inverseTemperature_le.md)
- [Theorem 3.8 · Weak disorder at zero inverse temperature](../results/DirectedPolymer.weakDisorder_zero.md) · theorem · `DirectedPolymer.weakDisorder_zero` · [map](DirectedPolymer.weakDisorder_zero.md)
- [Theorem 3.3 · Weak disorder below the critical point](../results/DirectedPolymer.weakDisorder_of_lt_criticalInverseTemperature.md) · theorem · `DirectedPolymer.weakDisorder_of_lt_criticalInverseTemperature` · [map](DirectedPolymer.weakDisorder_of_lt_criticalInverseTemperature.md)

### Second moments and convergence

- [Theorem 4.13 · Weak disorder under the second-moment condition](../results/DirectedPolymer.normalizedPointToPlane_second_moment_bound_and_weakDisorder.md) · theorem · `DirectedPolymer.normalizedPointToPlane_second_moment_bound_and_weakDisorder` · [map](DirectedPolymer.normalizedPointToPlane_second_moment_bound_and_weakDisorder.md)
- [Theorem 4.16 · Infinite second moment of the limit outside the L² regime in weak disorder](../results/DirectedPolymer.normalizedPointToPlane_limit_second_moment_eq_top_of_weakDisorder.md) · theorem · `DirectedPolymer.normalizedPointToPlane_limit_second_moment_eq_top_of_weakDisorder` · [map](DirectedPolymer.normalizedPointToPlane_limit_second_moment_eq_top_of_weakDisorder.md)
- [Theorem 4.3 · Uniform second-moment bounds at small inverse temperature](../results/DirectedPolymer.normalizedPointToPlane_uniform_small_beta_and_weakDisorder.md) · theorem · `DirectedPolymer.normalizedPointToPlane_uniform_small_beta_and_weakDisorder` · [map](DirectedPolymer.normalizedPointToPlane_uniform_small_beta_and_weakDisorder.md)

### Free energy and critical points

- [Theorem 5.44 · The second-moment threshold is at most the weak-disorder threshold](../results/DirectedPolymer.l2CriticalInverseTemperature_le_criticalInverseTemperature.md) · theorem · `DirectedPolymer.l2CriticalInverseTemperature_le_criticalInverseTemperature` · [map](DirectedPolymer.l2CriticalInverseTemperature_le_criticalInverseTemperature.md)
- [Theorem 5.46 · Positive thresholds in affine dimension at least three](../results/DirectedPolymer.criticalInverseTemperatures_pos_of_three_le_supportAffineDimension.md) · theorem · `DirectedPolymer.criticalInverseTemperatures_pos_of_three_le_supportAffineDimension` · [map](DirectedPolymer.criticalInverseTemperatures_pos_of_three_le_supportAffineDimension.md)
- [Theorem 5.2 · Zero normalized free energy up to the critical point](../results/DirectedPolymer.normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature` · [map](DirectedPolymer.normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature.md)

### Changes of measure and coarse graining

- [Theorem 7.3 · Negative normalized free energy implies strong disorder](../results/DirectedPolymer.strongDisorder_of_normalizedFreeEnergy_neg.md) · theorem · `DirectedPolymer.strongDisorder_of_normalizedFreeEnergy_neg` · [map](DirectedPolymer.strongDisorder_of_normalizedFreeEnergy_neg.md)
- [Theorem 7.44 · Weak disorder implies zero normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_eq_zero_of_weakDisorder.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_eq_zero_of_weakDisorder` · [map](DirectedPolymer.normalizedFreeEnergy_eq_zero_of_weakDisorder.md)

### Collision and entropy criteria

- [Theorem 10.12 · Weak disorder from a uniform moment bound of order greater than one](../results/DirectedPolymer.weakDisorder_of_uniform_rpow_moment_bound.md) · theorem · `DirectedPolymer.weakDisorder_of_uniform_rpow_moment_bound` · [map](DirectedPolymer.weakDisorder_of_uniform_rpow_moment_bound.md)
- [Theorem 10.14 · Necessary condition for strong disorder of simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_one_lt_variance_mul_green_of_strongDisorder.md) · theorem · `DirectedPolymer.simpleSymmetric_one_lt_variance_mul_green_of_strongDisorder` · [map](DirectedPolymer.simpleSymmetric_one_lt_variance_mul_green_of_strongDisorder.md)
- [Theorem 10.2 · Entropy criterion for strong disorder](../results/DirectedPolymer.strongDisorder_of_incrementEntropy_lt_klDiv.md) · theorem · `DirectedPolymer.strongDisorder_of_incrementEntropy_lt_klDiv` · [map](DirectedPolymer.strongDisorder_of_incrementEntropy_lt_klDiv.md)
- [Theorem 10.7 · Collision criterion for vanishing critical inverse temperatures](../results/DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top.md) · theorem · `DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top` · [map](DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top.md)
- [Theorem 10.1 · Recurrent collisions imply strong disorder for nonconstant disorder and admissible β ≠ 0](../results/DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top.md) · theorem · `DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top` · [map](DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top.md)
- [Theorem 10.11 · Strong disorder and divergence in probability of Wₙ under size bias](../results/DirectedPolymer.strongDisorder_iff_sizeBiased_tail_tendsto_one.md) · theorem · `DirectedPolymer.strongDisorder_iff_sizeBiased_tail_tendsto_one` · [map](DirectedPolymer.strongDisorder_iff_sizeBiased_tail_tendsto_one.md)
- [Theorem 10.3 · Weak disorder up to the second-moment boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.md) · theorem · `DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one` · [map](DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.md)
- [Theorem 10.6 · Simultaneous vanishing of the two critical inverse temperatures](../results/DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero.md) · theorem · `DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero` · [map](DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero.md)

### Convex order and disorder phases

- [Theorem 11.3 · Transfer of disorder phases by convex order](../results/DirectedPolymer.disorderPhases_of_convexOrder.md) · theorem · `DirectedPolymer.disorderPhases_of_convexOrder` · [map](DirectedPolymer.disorderPhases_of_convexOrder.md)
- [Theorem 11.16 · Weak disorder and integrability of the all-time supremum of Wₙ](../results/DirectedPolymer.weakDisorder_iff_lintegral_iSup_lt_top.md) · theorem · `DirectedPolymer.weakDisorder_iff_lintegral_iSup_lt_top` · [map](DirectedPolymer.weakDisorder_iff_lintegral_iSup_lt_top.md)

### Crossings and moments in weak disorder

- [Theorem 12.10 · Disorder phases from the mean at the first crossing](../results/DirectedPolymer.disorderPhases_iff_first_crossing_mean.md) · theorem · `DirectedPolymer.disorderPhases_iff_first_crossing_mean` · [map](DirectedPolymer.disorderPhases_iff_first_crossing_mean.md)
- [Theorem 12.2 · Weak disorder criterion via a uniform negative moment bound](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.md) · theorem · `DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound` · [map](DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.md)
- [Theorem 12.1 · Weak disorder criterion via a uniform moment bound of order 1 < p < 2](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md) · theorem · `DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound` · [map](DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md)

### Spatial covariance and meetings of two paths

- [Theorem 13.24 · Logarithmic bound on the conditional mean meeting count over all durations](../results/DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le.md) · theorem · `DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le` · [map](DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le.md)
- [Theorem 13.25 · Almost sure convergence of the conditional mean meeting count](../results/DirectedPolymer.ae_tendsto_expected_collision_count_of_variance_mul_green_lt_one.md) · theorem · `DirectedPolymer.ae_tendsto_expected_collision_count_of_variance_mul_green_lt_one` · [map](DirectedPolymer.ae_tendsto_expected_collision_count_of_variance_mul_green_lt_one.md)
- [Theorem 13.26 · Almost sure boundedness of the conditional mean meeting counts](../results/DirectedPolymer.ae_iSup_expected_collision_count_lt_top_of_variance_mul_green_lt_one.md) · theorem · `DirectedPolymer.ae_iSup_expected_collision_count_lt_top_of_variance_mul_green_lt_one` · [map](DirectedPolymer.ae_iSup_expected_collision_count_lt_top_of_variance_mul_green_lt_one.md)
- [Theorem 13.28 · Convergence in Lʳ of the conditional mean meeting count for every r > 0](../results/DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one.md) · theorem · `DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one` · [map](DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one.md)
- [Theorem 13.27 · Exponential tail of the maximal conditional mean meeting count](../results/DirectedPolymer.measure_iSup_expected_collision_count_ge_le.md) · theorem · `DirectedPolymer.measure_iSup_expected_collision_count_ge_le` · [map](DirectedPolymer.measure_iSup_expected_collision_count_ge_le.md)
- [Theorem 13.23 · Uniform exponential moments of the meeting count and its conditional mean](../results/DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap.md) · theorem · `DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap` · [map](DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap.md)

### Delocalization and removal of a layer

- [Theorem 14.3 · Average endpoint overlap criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap` · [map](DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap.md)
- [Theorem 14.6 · Vanishing expected full-path overlap in weak disorder](../results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_weakDisorder.md) · theorem · `DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_weakDisorder` · [map](DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_weakDisorder.md)
- [Theorem 14.2 · Vanishing mean maximal overlap on macroscopic intervals in weak disorder](../results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_weakDisorder.md) · theorem · `DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_weakDisorder` · [map](DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_weakDisorder.md)
- [Theorem 14.1 · Delocalization in weak disorder via the expected supremum of visit probabilities](../results/DirectedPolymer.tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder.md) · theorem · `DirectedPolymer.tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder` · [map](DirectedPolymer.tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder.md)
- [Theorem 14.7 · Vanishing mean overlap below the critical inverse temperature](../results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_lt_criticalInverseTemperature.md) · theorem · `DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_lt_criticalInverseTemperature` · [map](DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_lt_criticalInverseTemperature.md)
- [Theorem 14.8 · Vanishing mean maximal overlap on macroscopic intervals for 0 < β < β_c](../results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_lt_criticalInverseTemperature.md) · theorem · `DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_lt_criticalInverseTemperature` · [map](DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_lt_criticalInverseTemperature.md)
- [Theorem 14.5 · Vanishing expected supremum of single-time overlap over terminal times in weak disorder with nonconstant normalized weights](../results/DirectedPolymer.tendsto_expected_sup_single_time_overlap_zero_of_weakDisorder.md) · theorem · `DirectedPolymer.tendsto_expected_sup_single_time_overlap_zero_of_weakDisorder` · [map](DirectedPolymer.tendsto_expected_sup_single_time_overlap_zero_of_weakDisorder.md)

### Infinite-volume polymer measures

- [Theorem 16.15 · Uniform weighted bound on late meetings](../results/DirectedPolymer.weighted_expected_collision_count_tail_iSup.md) · theorem · `DirectedPolymer.weighted_expected_collision_count_tail_iSup` · [map](DirectedPolymer.weighted_expected_collision_count_tail_iSup.md)
- [Theorem 16.2 · Almost sure convergence in total variation on each fixed initial segment](../results/DirectedPolymer.ae_tendsto_polymerPrefixProbability_totalVariation.md) · theorem · `DirectedPolymer.ae_tendsto_polymerPrefixProbability_totalVariation` · [map](DirectedPolymer.ae_tendsto_polymerPrefixProbability_totalVariation.md)
- [Theorem 16.10 · Composition of infinite-volume transitions](../results/DirectedPolymer.infiniteVolumePolymerTransitionProbability_chapmanKolmogorov.md) · theorem · `DirectedPolymer.infiniteVolumePolymerTransitionProbability_chapmanKolmogorov` · [map](DirectedPolymer.infiniteVolumePolymerTransitionProbability_chapmanKolmogorov.md)
- [Theorem 16.11 · Consistency of infinite-volume initial segment probabilities](../results/DirectedPolymer.infiniteVolumePolymerPrefixProbability_consistent.md) · theorem · `DirectedPolymer.infiniteVolumePolymerPrefixProbability_consistent` · [map](DirectedPolymer.infiniteVolumePolymerPrefixProbability_consistent.md)
- [Theorem 16.17 · Tail bound on the maximal conditional mean number of late meetings](../results/DirectedPolymer.measure_iSup_expected_collision_count_tail_ge_le.md) · theorem · `DirectedPolymer.measure_iSup_expected_collision_count_tail_ge_le` · [map](DirectedPolymer.measure_iSup_expected_collision_count_tail_ge_le.md)
- [Theorem 16.13 · Almost sure convergence of visit probabilities at a fixed time](../results/DirectedPolymer.ae_tendsto_polymerVisitProbability_totalVariation.md) · theorem · `DirectedPolymer.ae_tendsto_polymerVisitProbability_totalVariation` · [map](DirectedPolymer.ae_tendsto_polymerVisitProbability_totalVariation.md)
- [Theorem 16.14 · Almost sure convergence to the infinite-volume conditional mean meeting count](../results/DirectedPolymer.ae_tendsto_expected_collision_count_infiniteVolume.md) · theorem · `DirectedPolymer.ae_tendsto_expected_collision_count_infiniteVolume` · [map](DirectedPolymer.ae_tendsto_expected_collision_count_infiniteVolume.md)
- [Theorem 16.1 · Existence of the infinite-volume polymer measure](../results/DirectedPolymer.exists_infiniteVolumePolymerMeasure.md) · theorem · `DirectedPolymer.exists_infiniteVolumePolymerMeasure` · [map](DirectedPolymer.exists_infiniteVolumePolymerMeasure.md)
- [Theorem 16.18 · Vanishing conditional mean of late meetings uniformly over terminal times](../results/DirectedPolymer.ae_tendsto_iSup_expected_collision_count_tail_zero.md) · theorem · `DirectedPolymer.ae_tendsto_iSup_expected_collision_count_tail_zero` · [map](DirectedPolymer.ae_tendsto_iSup_expected_collision_count_tail_zero.md)
- [Theorem 16.9 · One-step transitions in infinite volume](../results/DirectedPolymer.infiniteVolumePolymerTransitionProbability_one_step_and_sum.md) · theorem · `DirectedPolymer.infiniteVolumePolymerTransitionProbability_one_step_and_sum` · [map](DirectedPolymer.infiniteVolumePolymerTransitionProbability_one_step_and_sum.md)
- [Theorem 16.19 · Almost sure convergence of visit probabilities in ℓ² over times and sites](../results/DirectedPolymer.ae_tendsto_polymerVisitProbability_sum_squared_error_zero.md) · theorem · `DirectedPolymer.ae_tendsto_polymerVisitProbability_sum_squared_error_zero` · [map](DirectedPolymer.ae_tendsto_polymerVisitProbability_sum_squared_error_zero.md)
- [Theorem 16.16 · Weighted mean number of meetings in infinite volume](../results/DirectedPolymer.weighted_expected_collision_count_infiniteVolume.md) · theorem · `DirectedPolymer.weighted_expected_collision_count_infiniteVolume` · [map](DirectedPolymer.weighted_expected_collision_count_infiniteVolume.md)
- [Theorem 16.3 · Convergence in mean in total variation, uniformly over initial segment lengths](../results/DirectedPolymer.polymerPrefixProbability_totalVariation_uniform.md) · theorem · `DirectedPolymer.polymerPrefixProbability_totalVariation_uniform` · [map](DirectedPolymer.polymerPrefixProbability_totalVariation_uniform.md)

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

### Changes of measure and negative free energy

- [Theorem 19.27 · Lower bounds for the tail of the point-to-point supremum at arbitrarily high levels](../results/DirectedPolymer.arbitrarily_large_endpoint_exceedances_of_strongDisorder.md) · theorem · `DirectedPolymer.arbitrarily_large_endpoint_exceedances_of_strongDisorder` · [map](DirectedPolymer.arbitrarily_large_endpoint_exceedances_of_strongDisorder.md)
- [Theorem 19.32 · Weak disorder at the critical inverse temperature for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature.md) · theorem · `DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature` · [map](DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature.md)
- [Theorem 19.26 · Infinite expectation of the supremum of normalized point-to-point partition functions](../results/DirectedPolymer.expected_normalizedPointToPointPartitionFunctionSupremum_eq_top.md) · theorem · `DirectedPolymer.expected_normalizedPointToPointPartitionFunctionSupremum_eq_top` · [map](DirectedPolymer.expected_normalizedPointToPointPartitionFunctionSupremum_eq_top.md)
- [Theorem 19.2 · For β ≥ 0, normalized free energy is negative exactly above the weak-disorder threshold](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt` · [map](DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md)
- [Theorem 19.29 · Negative normalized free energy in strong disorder when σ(β)² G > 1](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_strongDisorder_of_one_lt_variance_mul_green.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_neg_of_strongDisorder_of_one_lt_variance_mul_green` · [map](DirectedPolymer.normalizedFreeEnergy_neg_of_strongDisorder_of_one_lt_variance_mul_green.md)
- [Theorem 19.28 · Short-block tails in strong disorder](../results/DirectedPolymer.logarithmic_short_block_tail_of_strongDisorder.md) · theorem · `DirectedPolymer.logarithmic_short_block_tail_of_strongDisorder` · [map](DirectedPolymer.logarithmic_short_block_tail_of_strongDisorder.md)
- [Theorem 19.30 · Equivalence of strong and very strong disorder above the second-moment threshold](../results/DirectedPolymer.strongDisorder_iff_normalizedFreeEnergy_neg_of_l2CriticalInverseTemperature_lt.md) · theorem · `DirectedPolymer.strongDisorder_iff_normalizedFreeEnergy_neg_of_l2CriticalInverseTemperature_lt` · [map](DirectedPolymer.strongDisorder_iff_normalizedFreeEnergy_neg_of_l2CriticalInverseTemperature_lt.md)
- [Theorem 19.3 · Strong and very strong disorder for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md) · theorem · `DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg` · [map](DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md)
- [Theorem 19.31 · Weak disorder at criticality above the second-moment threshold](../results/DirectedPolymer.weakDisorder_at_criticalInverseTemperature_of_l2CriticalInverseTemperature_lt.md) · theorem · `DirectedPolymer.weakDisorder_at_criticalInverseTemperature_of_l2CriticalInverseTemperature_lt` · [map](DirectedPolymer.weakDisorder_at_criticalInverseTemperature_of_l2CriticalInverseTemperature_lt.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
