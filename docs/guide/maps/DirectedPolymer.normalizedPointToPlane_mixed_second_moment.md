# Theorem 13.1 · Mixed second moment for unequal durations — dependency map

[Interactive map](DirectedPolymer.normalizedPointToPlane_mixed_second_moment.html) · [Dependency data](DirectedPolymer.normalizedPointToPlane_mixed_second_moment.json) · [Theorem 13.1 · Mixed second moment for unequal durations](../results/DirectedPolymer.normalizedPointToPlane_mixed_second_moment.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A3
#check DirectedPolymer.normalizedPointToPlane_mixed_second_moment
```

One import loads the prerequisites. Use the given walk law, an independent environment of common law ν and an admissible β. Fix the starting site unless the bound explicitly ranges over starts.

For two starts x and y at the same time, let h be the shorter duration. The expectation of the product of the normalized partition functions is one plus σ(β)² times the sum of q_k(x,y) b_(h−k) over 1 ≤ k ≤ h. This identity holds even for infinite σ(β)², with zero times infinity interpreted as zero.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Mixed second moment for unequal durations” shares an internal proof step with “Averaging two polymers with a function of the path”. The public counterpart is outside the dependency count.

“Mixed second moment for unequal durations” shares an internal proof step with “Meeting probabilities for different starting sites”. The public counterpart is outside the dependency count.

“Mixed second moment for unequal durations” uses “Meeting count for paths of different lengths”.

The internal step shared with “Averaging two polymers with a function of the path” uses “Expectation under two independent polymer laws”.

The internal step shared with “Meeting probabilities for different starting sites” uses “Collision Green function for two starting sites”.

## All indexed dependencies (29)

### Named in the type

- [Definition 1.3 · Normalized partition function with a free endpoint](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction.md)
- [Definition 13.4 · Meeting probability at a fixed time from two starting sites](../results/DirectedPolymer.referenceWalkCollisionProbabilityFromSites.md) · definition · `DirectedPolymer.referenceWalkCollisionProbabilityFromSites` · [map](DirectedPolymer.referenceWalkCollisionProbabilityFromSites.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 4.7 · Variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeightVariance.md) · definition · `DirectedPolymer.normalizedDisorderWeightVariance` · [map](DirectedPolymer.normalizedDisorderWeightVariance.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)
- [Definition 1.14 · Gibbs weight at a single site](../results/DirectedPolymer.gibbsFactor.md) · definition · `DirectedPolymer.gibbsFactor` · [map](DirectedPolymer.gibbsFactor.md)
- [Definition 1.55 · Normalized partition function with a fixed endpoint](../results/DirectedPolymer.normalizedPointToPointPartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPointPartitionFunction` · [map](DirectedPolymer.normalizedPointToPointPartitionFunction.md)
- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 1.56 · Transition probability of the reference walk](../results/DirectedPolymer.referenceWalkTransitionProbability.md) · definition · `DirectedPolymer.referenceWalkTransitionProbability` · [map](DirectedPolymer.referenceWalkTransitionProbability.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

### Additional ingredients in the proof

- [Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · definition · `DirectedPolymer.annealedFreeEnergy` · [map](DirectedPolymer.annealedFreeEnergy.md)
- [Definition 13.5 · Collision Green function for two starting sites](../results/DirectedPolymer.referenceWalkCollisionGreenFunctionFromSites.md) · definition · `DirectedPolymer.referenceWalkCollisionGreenFunctionFromSites` · [map](DirectedPolymer.referenceWalkCollisionGreenFunctionFromSites.md)
- [Definition 4.4 · Collision count at positive times](../results/DirectedPolymer.pathCollisionLocalTime.md) · definition · `DirectedPolymer.pathCollisionLocalTime` · [map](DirectedPolymer.pathCollisionLocalTime.md)
- [Definition 2.4 · Increment law of the difference walk](../results/DirectedPolymer.differenceStepDistribution.md) · definition · `DirectedPolymer.differenceStepDistribution` · [map](DirectedPolymer.differenceStepDistribution.md)
- [Definition 13.7 · Expectation under two independent polymer laws](../results/DirectedPolymer.polymerPairExpectation.md) · definition · `DirectedPolymer.polymerPairExpectation` · [map](DirectedPolymer.polymerPairExpectation.md)
- [Definition 4.6 · Collision Green function](../results/DirectedPolymer.referenceWalkCollisionGreenFunction.md) · definition · `DirectedPolymer.referenceWalkCollisionGreenFunction` · [map](DirectedPolymer.referenceWalkCollisionGreenFunction.md)
- [Theorem 1.60 · Mean normalized point-to-plane partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md)
- [Definition 13.6 · Meeting count for paths of different lengths](../results/DirectedPolymer.pathCollisionLocalTimeFromSites.md) · definition · `DirectedPolymer.pathCollisionLocalTimeFromSites` · [map](DirectedPolymer.pathCollisionLocalTimeFromSites.md)
- [Definition 4.5 · Meeting probability at a fixed time](../results/DirectedPolymer.referenceWalkCollisionProbability.md) · definition · `DirectedPolymer.referenceWalkCollisionProbability` · [map](DirectedPolymer.referenceWalkCollisionProbability.md)
- [Theorem 4.8 · Meeting probability from transition probabilities](../results/DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq.md) · theorem · `DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq` · [map](DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq.md)
- [Definition 1.54 · Field of normalized site weights](../results/DirectedPolymer.normalizedGibbsFactor.md) · definition · `DirectedPolymer.normalizedGibbsFactor` · [map](DirectedPolymer.normalizedGibbsFactor.md)
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Theorem 1.12 · Positivity of the point-to-plane partition function](../results/DirectedPolymer.pointToPlanePartitionFunction_pos.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_pos` · [map](DirectedPolymer.pointToPlanePartitionFunction_pos.md)
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum` · [map](DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)
- [Definition 1.13 · Polymer measure on paths](../results/DirectedPolymer.polymerMeasure.md) · definition · `DirectedPolymer.polymerMeasure` · [map](DirectedPolymer.polymerMeasure.md)

## Used by (11)

### Spatial covariance and meetings of two paths

- [Theorem 13.25 · Almost sure convergence of the conditional mean meeting count](../results/DirectedPolymer.ae_tendsto_expected_collision_count_of_variance_mul_green_lt_one.md) · theorem · `DirectedPolymer.ae_tendsto_expected_collision_count_of_variance_mul_green_lt_one` · [map](DirectedPolymer.ae_tendsto_expected_collision_count_of_variance_mul_green_lt_one.md)
- [Theorem 13.26 · Almost sure boundedness of the conditional mean meeting counts](../results/DirectedPolymer.ae_iSup_expected_collision_count_lt_top_of_variance_mul_green_lt_one.md) · theorem · `DirectedPolymer.ae_iSup_expected_collision_count_lt_top_of_variance_mul_green_lt_one` · [map](DirectedPolymer.ae_iSup_expected_collision_count_lt_top_of_variance_mul_green_lt_one.md)
- [Theorem 13.28 · Convergence in Lʳ of the conditional mean meeting count for every r > 0](../results/DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one.md) · theorem · `DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one` · [map](DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one.md)
- [Theorem 13.27 · Exponential tail of the maximal conditional mean meeting count](../results/DirectedPolymer.measure_iSup_expected_collision_count_ge_le.md) · theorem · `DirectedPolymer.measure_iSup_expected_collision_count_ge_le` · [map](DirectedPolymer.measure_iSup_expected_collision_count_ge_le.md)
- [Theorem 13.13 · Renewal representation of the second moment](../results/DirectedPolymer.normalizedPointToPlane_second_moments_eq_renewal_sums.md) · theorem · `DirectedPolymer.normalizedPointToPlane_second_moments_eq_renewal_sums` · [map](DirectedPolymer.normalizedPointToPlane_second_moments_eq_renewal_sums.md)

### Infinite-volume polymer measures

- [Theorem 16.15 · Uniform weighted bound on late meetings](../results/DirectedPolymer.weighted_expected_collision_count_tail_iSup.md) · theorem · `DirectedPolymer.weighted_expected_collision_count_tail_iSup` · [map](DirectedPolymer.weighted_expected_collision_count_tail_iSup.md)
- [Theorem 16.17 · Tail bound on the maximal conditional mean number of late meetings](../results/DirectedPolymer.measure_iSup_expected_collision_count_tail_ge_le.md) · theorem · `DirectedPolymer.measure_iSup_expected_collision_count_tail_ge_le` · [map](DirectedPolymer.measure_iSup_expected_collision_count_tail_ge_le.md)
- [Theorem 16.14 · Almost sure convergence to the infinite-volume conditional mean meeting count](../results/DirectedPolymer.ae_tendsto_expected_collision_count_infiniteVolume.md) · theorem · `DirectedPolymer.ae_tendsto_expected_collision_count_infiniteVolume` · [map](DirectedPolymer.ae_tendsto_expected_collision_count_infiniteVolume.md)
- [Theorem 16.18 · Vanishing conditional mean of late meetings uniformly over terminal times](../results/DirectedPolymer.ae_tendsto_iSup_expected_collision_count_tail_zero.md) · theorem · `DirectedPolymer.ae_tendsto_iSup_expected_collision_count_tail_zero` · [map](DirectedPolymer.ae_tendsto_iSup_expected_collision_count_tail_zero.md)
- [Theorem 16.19 · Almost sure convergence of visit probabilities in ℓ² over times and sites](../results/DirectedPolymer.ae_tendsto_polymerVisitProbability_sum_squared_error_zero.md) · theorem · `DirectedPolymer.ae_tendsto_polymerVisitProbability_sum_squared_error_zero` · [map](DirectedPolymer.ae_tendsto_polymerVisitProbability_sum_squared_error_zero.md)
- [Theorem 16.16 · Weighted mean number of meetings in infinite volume](../results/DirectedPolymer.weighted_expected_collision_count_infiniteVolume.md) · theorem · `DirectedPolymer.weighted_expected_collision_count_infiniteVolume` · [map](DirectedPolymer.weighted_expected_collision_count_infiniteVolume.md)

## Common internal steps outside the counts

- [Theorem 13.19 · Lower bound on the expected full-path overlap](../results/DirectedPolymer.expected_full_path_overlap_ge_of_finite_second_moment.md) · theorem · `DirectedPolymer.expected_full_path_overlap_ge_of_finite_second_moment` · [map](DirectedPolymer.expected_full_path_overlap_ge_of_finite_second_moment.md)
- [Theorem 13.22 · Explicit two-sided bounds on mean full-path overlap](../results/DirectedPolymer.expected_full_path_overlap_two_sided_of_variance_mul_green_lt_one.md) · theorem · `DirectedPolymer.expected_full_path_overlap_two_sided_of_variance_mul_green_lt_one` · [map](DirectedPolymer.expected_full_path_overlap_two_sided_of_variance_mul_green_lt_one.md)
- [Theorem 13.21 · Uniform bound on minus the expected logarithm of the normalized partition function](../results/DirectedPolymer.neg_expected_log_normalizedPointToPlane_le_of_variance_mul_green_lt_one.md) · theorem · `DirectedPolymer.neg_expected_log_normalizedPointToPlane_le_of_variance_mul_green_lt_one` · [map](DirectedPolymer.neg_expected_log_normalizedPointToPlane_le_of_variance_mul_green_lt_one.md)
- [Theorem 13.12 · Mixed second moment for two starting distributions](../results/DirectedPolymer.normalizedPointToPlane_averaged_mixed_second_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlane_averaged_mixed_second_moment` · [map](DirectedPolymer.normalizedPointToPlane_averaged_mixed_second_moment.md)
- [Theorem 13.10 · Spatial covariance of normalized partition functions at finite durations](../results/DirectedPolymer.normalizedPointToPlane_covariance.md) · theorem · `DirectedPolymer.normalizedPointToPlane_covariance` · [map](DirectedPolymer.normalizedPointToPlane_covariance.md)
- [Theorem 13.11 · Limiting spatial covariance and a finite-time error bound](../results/DirectedPolymer.normalizedPointToPlane_covariance_limit_and_error.md) · theorem · `DirectedPolymer.normalizedPointToPlane_covariance_limit_and_error` · [map](DirectedPolymer.normalizedPointToPlane_covariance_limit_and_error.md)
- [Theorem 13.9 · Averaging a weighted expectation over a pair of polymer paths](../results/DirectedPolymer.normalizedPointToPlane_mul_polymerPairExpectation_lintegral.md) · theorem · `DirectedPolymer.normalizedPointToPlane_mul_polymerPairExpectation_lintegral` · [map](DirectedPolymer.normalizedPointToPlane_mul_polymerPairExpectation_lintegral.md)
- [Theorem 13.14 · Transition-averaged mixed second moments and covariance](../results/DirectedPolymer.normalizedPointToPlane_transition_averaged_mixed_second_moment_and_covariance.md) · theorem · `DirectedPolymer.normalizedPointToPlane_transition_averaged_mixed_second_moment_and_covariance` · [map](DirectedPolymer.normalizedPointToPlane_transition_averaged_mixed_second_moment_and_covariance.md)
- [Theorem 13.8 · Meeting probability via the transition law of the difference walk](../results/DirectedPolymer.referenceWalkCollisionProbabilityFromSites_identities_and_bound.md) · theorem · `DirectedPolymer.referenceWalkCollisionProbabilityFromSites_identities_and_bound` · [map](DirectedPolymer.referenceWalkCollisionProbabilityFromSites_identities_and_bound.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
