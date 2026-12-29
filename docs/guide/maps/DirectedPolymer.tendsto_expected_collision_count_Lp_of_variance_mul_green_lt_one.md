# Theorem 13.28 · Convergence in Lʳ of the conditional mean meeting count for every r > 0 — dependency map

[Interactive map](DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one.html) · [Dependency data](DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one.json) · [Theorem 13.28 · Convergence in Lʳ of the conditional mean meeting count for every r > 0](../results/DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.OverlapAndDowncrossing.A4
#check DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one
```

One import loads the prerequisites. Fix the walk law, the disorder law and an admissible inverse temperature β. Assume G < ∞ and σ(β)² G < 1. Assume also that the normalized site weight has a finite negative moment of order −q for some q > 0.

Given the environment, take two independent polymer paths of length N from the same fixed site. Let R_N be the conditional expected fraction of times at which they meet among times 1 through N. Their conditional expected number of meetings is N R_N. Let L be the almost sure limit of N R_N from [Theorem 13.25](../results/DirectedPolymer.ae_tendsto_expected_collision_count_of_variance_mul_green_lt_one.md). For each fixed r > 0, both N R_N and L belong to Lʳ, and E[|N R_N − L|^r] tends to zero as N tends to infinity. This includes 0 < r < 1.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Convergence in Lʳ of the conditional mean meeting count for every r > 0” shares an internal proof step with “Almost sure convergence of the conditional meeting count”. The public counterpart is outside the dependency count.

“Convergence in Lʳ of the conditional mean meeting count for every r > 0” shares an internal proof step with “Exponential tail of the maximal conditional meeting count”. The public counterpart is outside the dependency count.

“Convergence in Lʳ of the conditional mean meeting count for every r > 0” uses “Weighted exponential moments of the meeting count”.

The internal step shared with “Almost sure convergence of the conditional meeting count” uses “Mixed second moment for unequal durations”.

The internal step shared with “Exponential tail of the maximal conditional meeting count” uses “Lower tail of the all-time infimum of the normalized partition function”.

“Weighted exponential moments of the meeting count” uses “Exact sum over rewarded meetings”.

## All indexed dependencies (69)

### Named in the type

- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)
- [Definition 4.6 · Collision Green function](../results/DirectedPolymer.referenceWalkCollisionGreenFunction.md) · definition · `DirectedPolymer.referenceWalkCollisionGreenFunction` · [map](DirectedPolymer.referenceWalkCollisionGreenFunction.md)
- [Definition 5.13 · Expected overlap on a time interval](../results/DirectedPolymer.expectedIntervalOverlap.md) · definition · `DirectedPolymer.expectedIntervalOverlap` · [map](DirectedPolymer.expectedIntervalOverlap.md)
- [Definition 1.14 · Gibbs weight at a single site](../results/DirectedPolymer.gibbsFactor.md) · definition · `DirectedPolymer.gibbsFactor` · [map](DirectedPolymer.gibbsFactor.md)
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 4.7 · Variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeightVariance.md) · definition · `DirectedPolymer.normalizedDisorderWeightVariance` · [map](DirectedPolymer.normalizedDisorderWeightVariance.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 4.5 · Meeting probability at a fixed time](../results/DirectedPolymer.referenceWalkCollisionProbability.md) · definition · `DirectedPolymer.referenceWalkCollisionProbability` · [map](DirectedPolymer.referenceWalkCollisionProbability.md)
- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Theorem 1.12 · Positivity of the point-to-plane partition function](../results/DirectedPolymer.pointToPlanePartitionFunction_pos.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_pos` · [map](DirectedPolymer.pointToPlanePartitionFunction_pos.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum` · [map](DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)
- [Definition 1.13 · Polymer measure on paths](../results/DirectedPolymer.polymerMeasure.md) · definition · `DirectedPolymer.polymerMeasure` · [map](DirectedPolymer.polymerMeasure.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)
- [Definition 5.11 · Polymer visit probability](../results/DirectedPolymer.polymerVisitProbability.md) · definition · `DirectedPolymer.polymerVisitProbability` · [map](DirectedPolymer.polymerVisitProbability.md)

### Additional ingredients in the proof

- [Theorem 11.14 · Conditional expectation of a convex function of the partition function ratio](../results/DirectedPolymer.condExp_convex_ratio_le.md) · theorem · `DirectedPolymer.condExp_convex_ratio_le` · [map](DirectedPolymer.condExp_convex_ratio_le.md)
- [Theorem 12.3 · First downward crossing criterion for a fixed negative moment](../results/DirectedPolymer.uniform_negative_moment_bound_iff_first_downcrossing_moment.md) · theorem · `DirectedPolymer.uniform_negative_moment_bound_iff_first_downcrossing_moment` · [map](DirectedPolymer.uniform_negative_moment_bound_iff_first_downcrossing_moment.md)
- [Theorem 7.9 · Jensen’s inequality for fractional moments](../results/DirectedPolymer.integrable_rpow_and_integral_rpow_le.md) · theorem · `DirectedPolymer.integrable_rpow_and_integral_rpow_le` · [map](DirectedPolymer.integrable_rpow_and_integral_rpow_le.md)
- [Theorem 12.13 · Lower tail of the all-time infimum of the normalized partition function](../results/DirectedPolymer.measure_inf_normalizedPointToPlane_le.md) · theorem · `DirectedPolymer.measure_inf_normalizedPointToPlane_le` · [map](DirectedPolymer.measure_inf_normalizedPointToPlane_le.md)
- [Theorem 1.63 · Real-valued martingale version of the normalized partition function](../results/DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction.md) · theorem · `DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction.md)
- [Theorem 4.13 · Weak disorder under the second-moment condition](../results/DirectedPolymer.normalizedPointToPlane_second_moment_bound_and_weakDisorder.md) · theorem · `DirectedPolymer.normalizedPointToPlane_second_moment_bound_and_weakDisorder` · [map](DirectedPolymer.normalizedPointToPlane_second_moment_bound_and_weakDisorder.md)
- [Theorem 3.22 · Almost sure convergence of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit.md)
- [Theorem 1.19 · Point-to-plane partition function at zero duration](../results/DirectedPolymer.pointToPlanePartitionFunction_zero_duration.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_zero_duration` · [map](DirectedPolymer.pointToPlanePartitionFunction_zero_duration.md)
- [Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · definition · `DirectedPolymer.annealedFreeEnergy` · [map](DirectedPolymer.annealedFreeEnergy.md)
- [Theorem 5.16 · Bounds on conditional and expected interval overlap](../results/DirectedPolymer.conditionalOverlap_and_expectedIntervalOverlap_bounds.md) · theorem · `DirectedPolymer.conditionalOverlap_and_expectedIntervalOverlap_bounds` · [map](DirectedPolymer.conditionalOverlap_and_expectedIntervalOverlap_bounds.md)
- [Definition 13.5 · Collision Green function for two starting sites](../results/DirectedPolymer.referenceWalkCollisionGreenFunctionFromSites.md) · definition · `DirectedPolymer.referenceWalkCollisionGreenFunctionFromSites` · [map](DirectedPolymer.referenceWalkCollisionGreenFunctionFromSites.md)
- [Theorem 3.25 · Maximal and fractional moments in strong disorder](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_strong_disorder_consequences.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_strong_disorder_consequences` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_strong_disorder_consequences.md)
- [Definition 4.4 · Collision count at positive times](../results/DirectedPolymer.pathCollisionLocalTime.md) · definition · `DirectedPolymer.pathCollisionLocalTime` · [map](DirectedPolymer.pathCollisionLocalTime.md)
- [Theorem 1.21 · Concatenation with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction_concatenation.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_concatenation` · [map](DirectedPolymer.pointToPlanePartitionFunction_concatenation.md)
- [Definition 2.4 · Increment law of the difference walk](../results/DirectedPolymer.differenceStepDistribution.md) · definition · `DirectedPolymer.differenceStepDistribution` · [map](DirectedPolymer.differenceStepDistribution.md)
- [Theorem 4.12 · Exact limit of the collision generating function](../results/DirectedPolymer.referenceWalk_collision_moment_monotone_and_iSup.md) · theorem · `DirectedPolymer.referenceWalk_collision_moment_monotone_and_iSup` · [map](DirectedPolymer.referenceWalk_collision_moment_monotone_and_iSup.md)
- [Definition 13.7 · Expectation under two independent polymer laws](../results/DirectedPolymer.polymerPairExpectation.md) · definition · `DirectedPolymer.polymerPairExpectation` · [map](DirectedPolymer.polymerPairExpectation.md)
- [Theorem 5.19 · Interval overlap of two independent polymer paths](../results/DirectedPolymer.expectedIntervalOverlap_eq_two_independent_polymer_paths.md) · theorem · `DirectedPolymer.expectedIntervalOverlap_eq_two_independent_polymer_paths` · [map](DirectedPolymer.expectedIntervalOverlap_eq_two_independent_polymer_paths.md)
- [Theorem 12.6 · Characterization of the first crossing time](../results/DirectedPolymer.firstCrossingTime_and_valueAtFirstCrossing.md) · theorem · `DirectedPolymer.firstCrossingTime_and_valueAtFirstCrossing` · [map](DirectedPolymer.firstCrossingTime_and_valueAtFirstCrossing.md)
- [Theorem 1.60 · Mean normalized point-to-plane partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md)
- [Definition 12.4 · First crossing time after time zero](../results/DirectedPolymer.firstCrossingTime.md) · definition · `DirectedPolymer.firstCrossingTime` · [map](DirectedPolymer.firstCrossingTime.md)
- [Definition 1.57 · Disorder filtration](../results/DirectedPolymer.disorderFiltration.md) · definition · `DirectedPolymer.disorderFiltration` · [map](DirectedPolymer.disorderFiltration.md)
- [Definition 11.10 · Law of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw.md)
- [Theorem 12.12 · Monotone convergence of negative moments](../results/DirectedPolymer.normalizedPointToPlane_negative_moment_limit_and_supremum.md) · theorem · `DirectedPolymer.normalizedPointToPlane_negative_moment_limit_and_supremum` · [map](DirectedPolymer.normalizedPointToPlane_negative_moment_limit_and_supremum.md)
- [Definition 3.21 · Lower limit of the normalized partition functions](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit.md)
- [Definition 13.6 · Meeting count for paths of different lengths](../results/DirectedPolymer.pathCollisionLocalTimeFromSites.md) · definition · `DirectedPolymer.pathCollisionLocalTimeFromSites` · [map](DirectedPolymer.pathCollisionLocalTimeFromSites.md)
- [Theorem 4.8 · Meeting probability from transition probabilities](../results/DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq.md) · theorem · `DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq` · [map](DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq.md)
- [Theorem 13.1 · Mixed second moment for unequal durations](../results/DirectedPolymer.normalizedPointToPlane_mixed_second_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlane_mixed_second_moment` · [map](DirectedPolymer.normalizedPointToPlane_mixed_second_moment.md)
- [Theorem 5.14 · Normalization of visit probabilities](../results/DirectedPolymer.polymerVisitProbability_normalization_and_bounds.md) · theorem · `DirectedPolymer.polymerVisitProbability_normalization_and_bounds` · [map](DirectedPolymer.polymerVisitProbability_normalization_and_bounds.md)
- [Definition 1.55 · Normalized partition function with a fixed endpoint](../results/DirectedPolymer.normalizedPointToPointPartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPointPartitionFunction` · [map](DirectedPolymer.normalizedPointToPointPartitionFunction.md)
- [Definition 1.3 · Normalized partition function with a free endpoint](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction.md)
- [Definition 1.54 · Field of normalized site weights](../results/DirectedPolymer.normalizedGibbsFactor.md) · definition · `DirectedPolymer.normalizedGibbsFactor` · [map](DirectedPolymer.normalizedGibbsFactor.md)
- [Theorem 4.30 · Partition function ratio after adding one layer](../results/DirectedPolymer.normalizedPointToPlane_ratio_eq_predictive_weighted_mean.md) · theorem · `DirectedPolymer.normalizedPointToPlane_ratio_eq_predictive_weighted_mean` · [map](DirectedPolymer.normalizedPointToPlane_ratio_eq_predictive_weighted_mean.md)
- [Definition 5.12 · Overlap with a fixed path](../results/DirectedPolymer.conditionalOverlap.md) · definition · `DirectedPolymer.conditionalOverlap` · [map](DirectedPolymer.conditionalOverlap.md)
- [Definition 4.27 · Predictive endpoint distribution](../results/DirectedPolymer.predictiveEndpointProbability.md) · definition · `DirectedPolymer.predictiveEndpointProbability` · [map](DirectedPolymer.predictiveEndpointProbability.md)
- [Definition 4.28 · Predictive endpoint overlap](../results/DirectedPolymer.predictiveEndpointOverlap.md) · definition · `DirectedPolymer.predictiveEndpointOverlap` · [map](DirectedPolymer.predictiveEndpointOverlap.md)
- [Definition 13.4 · Meeting probability at a fixed time from two starting sites](../results/DirectedPolymer.referenceWalkCollisionProbabilityFromSites.md) · definition · `DirectedPolymer.referenceWalkCollisionProbabilityFromSites` · [map](DirectedPolymer.referenceWalkCollisionProbabilityFromSites.md)
- [Theorem 11.11 · Independence of the partition function law from the starting point](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw_eq_map_and_mean.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw_eq_map_and_mean` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw_eq_map_and_mean.md)
- [Definition 3.12 · Space and time shifts of the environment](../results/DirectedPolymer.environmentShift.md) · definition · `DirectedPolymer.environmentShift` · [map](DirectedPolymer.environmentShift.md)
- [Definition 3.13 · Strong disorder](../results/DirectedPolymer.StrongDisorder.md) · definition · `DirectedPolymer.StrongDisorder` · [map](DirectedPolymer.StrongDisorder.md)
- [Theorem 1.62 · Martingale property of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property.md)
- [Theorem 1.58 · Mean of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_mean_one.md) · theorem · `DirectedPolymer.normalizedDisorderWeight_mean_one` · [map](DirectedPolymer.normalizedDisorderWeight_mean_one.md)
- [Theorem 4.29 · Normalization of the predictive endpoint distribution](../results/DirectedPolymer.predictiveEndpointProbability_normalization_and_overlap_bounds.md) · theorem · `DirectedPolymer.predictiveEndpointProbability_normalization_and_overlap_bounds` · [map](DirectedPolymer.predictiveEndpointProbability_normalization_and_overlap_bounds.md)
- [Definition 1.56 · Transition probability of the reference walk](../results/DirectedPolymer.referenceWalkTransitionProbability.md) · definition · `DirectedPolymer.referenceWalkTransitionProbability` · [map](DirectedPolymer.referenceWalkTransitionProbability.md)
- [Theorem 3.16 · Translation of normalized partition functions](../results/DirectedPolymer.normalizedPartitionFunctions_environmentShift.md) · theorem · `DirectedPolymer.normalizedPartitionFunctions_environmentShift` · [map](DirectedPolymer.normalizedPartitionFunctions_environmentShift.md)
- [Theorem 3.2 · Uniform integrability criterion for weak disorder](../results/DirectedPolymer.disorderPhases_iff_uniformIntegrable.md) · theorem · `DirectedPolymer.disorderPhases_iff_uniformIntegrable` · [map](DirectedPolymer.disorderPhases_iff_uniformIntegrable.md)
- [Definition 12.5 · Value at the first crossing](../results/DirectedPolymer.valueAtFirstCrossing.md) · definition · `DirectedPolymer.valueAtFirstCrossing` · [map](DirectedPolymer.valueAtFirstCrossing.md)
- [Theorem 5.15 · Visit probability from two partition functions](../results/DirectedPolymer.polymerVisitProbability_eq_partition_function_ratio.md) · theorem · `DirectedPolymer.polymerVisitProbability_eq_partition_function_ratio` · [map](DirectedPolymer.polymerVisitProbability_eq_partition_function_ratio.md)
- [Definition 3.1 · Weak disorder](../results/DirectedPolymer.WeakDisorder.md) · definition · `DirectedPolymer.WeakDisorder` · [map](DirectedPolymer.WeakDisorder.md)
- [Theorem 13.16 · Weighted exponential moments of the meeting count](../results/DirectedPolymer.normalizedPointToPlane_weighted_collision_exponential_moment_iSup.md) · theorem · `DirectedPolymer.normalizedPointToPlane_weighted_collision_exponential_moment_iSup` · [map](DirectedPolymer.normalizedPointToPlane_weighted_collision_exponential_moment_iSup.md)
- [Theorem 13.15 · Criterion for a positive collision tilt](../results/DirectedPolymer.exists_positive_collision_tilt_iff.md) · theorem · `DirectedPolymer.exists_positive_collision_tilt_iff` · [map](DirectedPolymer.exists_positive_collision_tilt_iff.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 13.25 · Almost sure convergence of the conditional mean meeting count](../results/DirectedPolymer.ae_tendsto_expected_collision_count_of_variance_mul_green_lt_one.md) · theorem · `DirectedPolymer.ae_tendsto_expected_collision_count_of_variance_mul_green_lt_one` · [map](DirectedPolymer.ae_tendsto_expected_collision_count_of_variance_mul_green_lt_one.md)
- [Theorem 13.27 · Exponential tail of the maximal conditional mean meeting count](../results/DirectedPolymer.measure_iSup_expected_collision_count_ge_le.md) · theorem · `DirectedPolymer.measure_iSup_expected_collision_count_ge_le` · [map](DirectedPolymer.measure_iSup_expected_collision_count_ge_le.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
