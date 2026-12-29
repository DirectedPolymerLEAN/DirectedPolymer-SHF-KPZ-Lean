# Theorem 13.13 · Renewal representation of the second moment — dependency map

[Interactive map](DirectedPolymer.normalizedPointToPlane_second_moments_eq_renewal_sums.html) · [Dependency data](DirectedPolymer.normalizedPointToPlane_second_moments_eq_renewal_sums.json) · [Theorem 13.13 · Renewal representation of the second moment](../results/DirectedPolymer.normalizedPointToPlane_second_moments_eq_renewal_sums.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.RenewalMoments.M5_2
#check DirectedPolymer.normalizedPointToPlane_second_moments_eq_renewal_sums
```

One import loads the prerequisites. Fix a lattice increment law, a starting site and an admissible β. Require independent copies of the disorder, finite σ(β)² and two times with 0 ≤ s ≤ t.

The normalized partition function from time zero to t has second moment b_t. For a second variable, run the reference walk for s steps and average the partition function from s to t against its position at s. Its second moment is 1 + σ(β)² ∑ u_r b_(t−r) over s < r ≤ t. Both variables are square integrable.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Renewal representation of the second moment” uses “Mixed second moment for unequal durations”.

“Renewal representation of the second moment” uses “Splitting at the last gap”.

“Renewal representation of the second moment” uses “Transition-averaged mixed second moments and covariance”.

“Mixed second moment for unequal durations” uses “Meeting count for paths of different lengths”.

“Splitting at the last gap” uses “Renewal mass between two times”.

“Transition-averaged mixed second moments and covariance” uses “Mixed second moment for two starting distributions”.

## All indexed dependencies (39)

### Named in the type

- [Definition 4.5 · Meeting probability at a fixed time](../results/DirectedPolymer.referenceWalkCollisionProbability.md) · definition · `DirectedPolymer.referenceWalkCollisionProbability` · [map](DirectedPolymer.referenceWalkCollisionProbability.md)
- [Definition 1.3 · Normalized partition function with a free endpoint](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction.md)
- [Definition 9.1 · Renewal mass between two times](../results/DirectedPolymer.renewalMassFunction.md) · definition · `DirectedPolymer.renewalMassFunction` · [map](DirectedPolymer.renewalMassFunction.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 1.56 · Transition probability of the reference walk](../results/DirectedPolymer.referenceWalkTransitionProbability.md) · definition · `DirectedPolymer.referenceWalkTransitionProbability` · [map](DirectedPolymer.referenceWalkTransitionProbability.md)
- [Definition 4.7 · Variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeightVariance.md) · definition · `DirectedPolymer.normalizedDisorderWeightVariance` · [map](DirectedPolymer.normalizedDisorderWeightVariance.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)
- [Definition 9.4 · Convolution with a prescribed number of gaps](../results/DirectedPolymer.renewalKernelConvolution.md) · definition · `DirectedPolymer.renewalKernelConvolution` · [map](DirectedPolymer.renewalKernelConvolution.md)
- [Definition 1.14 · Gibbs weight at a single site](../results/DirectedPolymer.gibbsFactor.md) · definition · `DirectedPolymer.gibbsFactor` · [map](DirectedPolymer.gibbsFactor.md)
- [Definition 1.55 · Normalized partition function with a fixed endpoint](../results/DirectedPolymer.normalizedPointToPointPartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPointPartitionFunction` · [map](DirectedPolymer.normalizedPointToPointPartitionFunction.md)
- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

### Additional ingredients in the proof

- [Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · definition · `DirectedPolymer.annealedFreeEnergy` · [map](DirectedPolymer.annealedFreeEnergy.md)
- [Definition 13.5 · Collision Green function for two starting sites](../results/DirectedPolymer.referenceWalkCollisionGreenFunctionFromSites.md) · definition · `DirectedPolymer.referenceWalkCollisionGreenFunctionFromSites` · [map](DirectedPolymer.referenceWalkCollisionGreenFunctionFromSites.md)
- [Theorem 2.5 · Composition of reference walk transitions](../results/DirectedPolymer.referenceWalkTransitionProbability_concatenation.md) · theorem · `DirectedPolymer.referenceWalkTransitionProbability_concatenation` · [map](DirectedPolymer.referenceWalkTransitionProbability_concatenation.md)
- [Definition 4.4 · Collision count at positive times](../results/DirectedPolymer.pathCollisionLocalTime.md) · definition · `DirectedPolymer.pathCollisionLocalTime` · [map](DirectedPolymer.pathCollisionLocalTime.md)
- [Theorem 1.21 · Concatenation with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction_concatenation.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_concatenation` · [map](DirectedPolymer.pointToPlanePartitionFunction_concatenation.md)
- [Definition 2.4 · Increment law of the difference walk](../results/DirectedPolymer.differenceStepDistribution.md) · definition · `DirectedPolymer.differenceStepDistribution` · [map](DirectedPolymer.differenceStepDistribution.md)
- [Definition 13.7 · Expectation under two independent polymer laws](../results/DirectedPolymer.polymerPairExpectation.md) · definition · `DirectedPolymer.polymerPairExpectation` · [map](DirectedPolymer.polymerPairExpectation.md)
- [Definition 4.6 · Collision Green function](../results/DirectedPolymer.referenceWalkCollisionGreenFunction.md) · definition · `DirectedPolymer.referenceWalkCollisionGreenFunction` · [map](DirectedPolymer.referenceWalkCollisionGreenFunction.md)
- [Theorem 1.60 · Mean normalized point-to-plane partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md)
- [Definition 13.6 · Meeting count for paths of different lengths](../results/DirectedPolymer.pathCollisionLocalTimeFromSites.md) · definition · `DirectedPolymer.pathCollisionLocalTimeFromSites` · [map](DirectedPolymer.pathCollisionLocalTimeFromSites.md)
- [Theorem 13.8 · Meeting probability via the transition law of the difference walk](../results/DirectedPolymer.referenceWalkCollisionProbabilityFromSites_identities_and_bound.md) · theorem · `DirectedPolymer.referenceWalkCollisionProbabilityFromSites_identities_and_bound` · [map](DirectedPolymer.referenceWalkCollisionProbabilityFromSites_identities_and_bound.md)
- [Theorem 4.8 · Meeting probability from transition probabilities](../results/DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq.md) · theorem · `DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq` · [map](DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq.md)
- [Theorem 13.12 · Mixed second moment for two starting distributions](../results/DirectedPolymer.normalizedPointToPlane_averaged_mixed_second_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlane_averaged_mixed_second_moment` · [map](DirectedPolymer.normalizedPointToPlane_averaged_mixed_second_moment.md)
- [Theorem 13.1 · Mixed second moment for unequal durations](../results/DirectedPolymer.normalizedPointToPlane_mixed_second_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlane_mixed_second_moment` · [map](DirectedPolymer.normalizedPointToPlane_mixed_second_moment.md)
- [Definition 1.54 · Field of normalized site weights](../results/DirectedPolymer.normalizedGibbsFactor.md) · definition · `DirectedPolymer.normalizedGibbsFactor` · [map](DirectedPolymer.normalizedGibbsFactor.md)
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Theorem 1.12 · Positivity of the point-to-plane partition function](../results/DirectedPolymer.pointToPlanePartitionFunction_pos.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_pos` · [map](DirectedPolymer.pointToPlanePartitionFunction_pos.md)
- [Definition 13.4 · Meeting probability at a fixed time from two starting sites](../results/DirectedPolymer.referenceWalkCollisionProbabilityFromSites.md) · definition · `DirectedPolymer.referenceWalkCollisionProbabilityFromSites` · [map](DirectedPolymer.referenceWalkCollisionProbabilityFromSites.md)
- [Theorem 9.25 · Renewal mass at the starting time](../results/DirectedPolymer.renewalMassFunction_self.md) · theorem · `DirectedPolymer.renewalMassFunction_self` · [map](DirectedPolymer.renewalMassFunction_self.md)
- [Theorem 9.27 · Renewal equation at the last gap](../results/DirectedPolymer.renewalMassFunction_eq_sum_last_gap.md) · theorem · `DirectedPolymer.renewalMassFunction_eq_sum_last_gap` · [map](DirectedPolymer.renewalMassFunction_eq_sum_last_gap.md)
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum` · [map](DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)
- [Definition 1.13 · Polymer measure on paths](../results/DirectedPolymer.polymerMeasure.md) · definition · `DirectedPolymer.polymerMeasure` · [map](DirectedPolymer.polymerMeasure.md)
- [Theorem 13.14 · Transition-averaged mixed second moments and covariance](../results/DirectedPolymer.normalizedPointToPlane_transition_averaged_mixed_second_moment_and_covariance.md) · theorem · `DirectedPolymer.normalizedPointToPlane_transition_averaged_mixed_second_moment_and_covariance` · [map](DirectedPolymer.normalizedPointToPlane_transition_averaged_mixed_second_moment_and_covariance.md)

## Used by (6)

### Infinite-volume polymer measures

- [Theorem 16.15 · Uniform weighted bound on late meetings](../results/DirectedPolymer.weighted_expected_collision_count_tail_iSup.md) · theorem · `DirectedPolymer.weighted_expected_collision_count_tail_iSup` · [map](DirectedPolymer.weighted_expected_collision_count_tail_iSup.md)
- [Theorem 16.17 · Tail bound on the maximal conditional mean number of late meetings](../results/DirectedPolymer.measure_iSup_expected_collision_count_tail_ge_le.md) · theorem · `DirectedPolymer.measure_iSup_expected_collision_count_tail_ge_le` · [map](DirectedPolymer.measure_iSup_expected_collision_count_tail_ge_le.md)
- [Theorem 16.14 · Almost sure convergence to the infinite-volume conditional mean meeting count](../results/DirectedPolymer.ae_tendsto_expected_collision_count_infiniteVolume.md) · theorem · `DirectedPolymer.ae_tendsto_expected_collision_count_infiniteVolume` · [map](DirectedPolymer.ae_tendsto_expected_collision_count_infiniteVolume.md)
- [Theorem 16.18 · Vanishing conditional mean of late meetings uniformly over terminal times](../results/DirectedPolymer.ae_tendsto_iSup_expected_collision_count_tail_zero.md) · theorem · `DirectedPolymer.ae_tendsto_iSup_expected_collision_count_tail_zero` · [map](DirectedPolymer.ae_tendsto_iSup_expected_collision_count_tail_zero.md)
- [Theorem 16.19 · Almost sure convergence of visit probabilities in ℓ² over times and sites](../results/DirectedPolymer.ae_tendsto_polymerVisitProbability_sum_squared_error_zero.md) · theorem · `DirectedPolymer.ae_tendsto_polymerVisitProbability_sum_squared_error_zero` · [map](DirectedPolymer.ae_tendsto_polymerVisitProbability_sum_squared_error_zero.md)
- [Theorem 16.16 · Weighted mean number of meetings in infinite volume](../results/DirectedPolymer.weighted_expected_collision_count_infiniteVolume.md) · theorem · `DirectedPolymer.weighted_expected_collision_count_infiniteVolume` · [map](DirectedPolymer.weighted_expected_collision_count_infiniteVolume.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
