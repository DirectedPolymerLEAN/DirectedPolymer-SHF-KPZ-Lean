# Theorem 13.19 · Lower bound on the expected full-path overlap — dependency map

[Interactive map](DirectedPolymer.expected_full_path_overlap_ge_of_finite_second_moment.html) · [Dependency data](DirectedPolymer.expected_full_path_overlap_ge_of_finite_second_moment.json) · [Theorem 13.19 · Lower bound on the expected full-path overlap](../results/DirectedPolymer.expected_full_path_overlap_ge_of_finite_second_moment.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B5
#check DirectedPolymer.expected_full_path_overlap_ge_of_finite_second_moment
```

One import loads the prerequisites. Use the given walk law, an independent environment of common law ν and an admissible β. Fix the starting site unless the bound explicitly ranges over starts.

If σ(β)² is finite, W has a finite positive second moment b_N for each N ≥ 1. The sum of q_k(0,0) over 1 ≤ k ≤ N, divided by N b_N, is a lower bound for E[R_N].

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“A lower bound on expected full-path overlap” shares an internal proof step with “Mixed second moment for unequal durations”. The public counterpart is outside the dependency count.

“A lower bound on expected full-path overlap” uses “Visit probability from a cut at the visit”.

“A lower bound on expected full-path overlap” uses “Expected number of meetings at positive times”.

The internal step shared with “Mixed second moment for unequal durations” uses “Meeting count for paths of different lengths”.

“Expected number of meetings at positive times” uses “Meeting probability at a fixed time”.

## All indexed dependencies (34)

### Named in the type

- [Definition 5.13 · Expected overlap on a time interval](../results/DirectedPolymer.expectedIntervalOverlap.md) · definition · `DirectedPolymer.expectedIntervalOverlap` · [map](DirectedPolymer.expectedIntervalOverlap.md)
- [Definition 1.14 · Gibbs weight at a single site](../results/DirectedPolymer.gibbsFactor.md) · definition · `DirectedPolymer.gibbsFactor` · [map](DirectedPolymer.gibbsFactor.md)
- [Definition 4.5 · Meeting probability at a fixed time](../results/DirectedPolymer.referenceWalkCollisionProbability.md) · definition · `DirectedPolymer.referenceWalkCollisionProbability` · [map](DirectedPolymer.referenceWalkCollisionProbability.md)
- [Definition 1.3 · Normalized partition function with a free endpoint](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction.md)
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 4.7 · Variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeightVariance.md) · definition · `DirectedPolymer.normalizedDisorderWeightVariance` · [map](DirectedPolymer.normalizedDisorderWeightVariance.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)
- [Definition 1.55 · Normalized partition function with a fixed endpoint](../results/DirectedPolymer.normalizedPointToPointPartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPointPartitionFunction` · [map](DirectedPolymer.normalizedPointToPointPartitionFunction.md)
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

- [Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · definition · `DirectedPolymer.annealedFreeEnergy` · [map](DirectedPolymer.annealedFreeEnergy.md)
- [Theorem 5.16 · Bounds on conditional and expected interval overlap](../results/DirectedPolymer.conditionalOverlap_and_expectedIntervalOverlap_bounds.md) · theorem · `DirectedPolymer.conditionalOverlap_and_expectedIntervalOverlap_bounds` · [map](DirectedPolymer.conditionalOverlap_and_expectedIntervalOverlap_bounds.md)
- [Definition 13.5 · Collision Green function for two starting sites](../results/DirectedPolymer.referenceWalkCollisionGreenFunctionFromSites.md) · definition · `DirectedPolymer.referenceWalkCollisionGreenFunctionFromSites` · [map](DirectedPolymer.referenceWalkCollisionGreenFunctionFromSites.md)
- [Definition 4.4 · Collision count at positive times](../results/DirectedPolymer.pathCollisionLocalTime.md) · definition · `DirectedPolymer.pathCollisionLocalTime` · [map](DirectedPolymer.pathCollisionLocalTime.md)
- [Definition 2.4 · Increment law of the difference walk](../results/DirectedPolymer.differenceStepDistribution.md) · definition · `DirectedPolymer.differenceStepDistribution` · [map](DirectedPolymer.differenceStepDistribution.md)
- [Definition 13.7 · Expectation under two independent polymer laws](../results/DirectedPolymer.polymerPairExpectation.md) · definition · `DirectedPolymer.polymerPairExpectation` · [map](DirectedPolymer.polymerPairExpectation.md)
- [Definition 4.6 · Collision Green function](../results/DirectedPolymer.referenceWalkCollisionGreenFunction.md) · definition · `DirectedPolymer.referenceWalkCollisionGreenFunction` · [map](DirectedPolymer.referenceWalkCollisionGreenFunction.md)
- [Theorem 1.60 · Mean normalized point-to-plane partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md)
- [Definition 13.6 · Meeting count for paths of different lengths](../results/DirectedPolymer.pathCollisionLocalTimeFromSites.md) · definition · `DirectedPolymer.pathCollisionLocalTimeFromSites` · [map](DirectedPolymer.pathCollisionLocalTimeFromSites.md)
- [Theorem 4.8 · Meeting probability from transition probabilities](../results/DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq.md) · theorem · `DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq` · [map](DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq.md)
- [Definition 1.54 · Field of normalized site weights](../results/DirectedPolymer.normalizedGibbsFactor.md) · definition · `DirectedPolymer.normalizedGibbsFactor` · [map](DirectedPolymer.normalizedGibbsFactor.md)
- [Definition 5.12 · Overlap with a fixed path](../results/DirectedPolymer.conditionalOverlap.md) · definition · `DirectedPolymer.conditionalOverlap` · [map](DirectedPolymer.conditionalOverlap.md)
- [Definition 13.4 · Meeting probability at a fixed time from two starting sites](../results/DirectedPolymer.referenceWalkCollisionProbabilityFromSites.md) · definition · `DirectedPolymer.referenceWalkCollisionProbabilityFromSites` · [map](DirectedPolymer.referenceWalkCollisionProbabilityFromSites.md)
- [Definition 1.56 · Transition probability of the reference walk](../results/DirectedPolymer.referenceWalkTransitionProbability.md) · definition · `DirectedPolymer.referenceWalkTransitionProbability` · [map](DirectedPolymer.referenceWalkTransitionProbability.md)
- [Theorem 5.15 · Visit probability from two partition functions](../results/DirectedPolymer.polymerVisitProbability_eq_partition_function_ratio.md) · theorem · `DirectedPolymer.polymerVisitProbability_eq_partition_function_ratio` · [map](DirectedPolymer.polymerVisitProbability_eq_partition_function_ratio.md)

## Used by (2)

### Spatial covariance and meetings of two paths

- [Theorem 13.22 · Explicit two-sided bounds on mean full-path overlap](../results/DirectedPolymer.expected_full_path_overlap_two_sided_of_variance_mul_green_lt_one.md) · theorem · `DirectedPolymer.expected_full_path_overlap_two_sided_of_variance_mul_green_lt_one` · [map](DirectedPolymer.expected_full_path_overlap_two_sided_of_variance_mul_green_lt_one.md)
- [Theorem 13.3 · Expected full-path overlap of order 1/N for a polymer of length N](../results/DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds.md) · theorem · `DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds` · [map](DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds.md)

## Common internal steps outside the counts

- [Theorem 13.1 · Mixed second moment for unequal durations](../results/DirectedPolymer.normalizedPointToPlane_mixed_second_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlane_mixed_second_moment` · [map](DirectedPolymer.normalizedPointToPlane_mixed_second_moment.md)
- [Theorem 13.9 · Averaging a weighted expectation over a pair of polymer paths](../results/DirectedPolymer.normalizedPointToPlane_mul_polymerPairExpectation_lintegral.md) · theorem · `DirectedPolymer.normalizedPointToPlane_mul_polymerPairExpectation_lintegral` · [map](DirectedPolymer.normalizedPointToPlane_mul_polymerPairExpectation_lintegral.md)
- [Theorem 13.20 · Exponential collision and overlap bounds for Gaussian disorder](../results/DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian.md) · theorem · `DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian` · [map](DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian.md)
- [Theorem 13.8 · Meeting probability via the transition law of the difference walk](../results/DirectedPolymer.referenceWalkCollisionProbabilityFromSites_identities_and_bound.md) · theorem · `DirectedPolymer.referenceWalkCollisionProbabilityFromSites_identities_and_bound` · [map](DirectedPolymer.referenceWalkCollisionProbabilityFromSites_identities_and_bound.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
