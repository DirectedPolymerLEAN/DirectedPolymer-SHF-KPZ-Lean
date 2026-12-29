# Spatial covariance and meetings of two paths

Compare different starting sites and durations. Count only meetings after the starting time and separate the count from the fraction of meeting times.

[Compare with the literature](../comparisons.html#topic-13) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Read in a browser](mixed.html)

## Meeting probabilities and mixed second moments

[Definition 13.4 · Meeting probability at a fixed time from two starting sites](../results/DirectedPolymer.referenceWalkCollisionProbabilityFromSites.md) · [JSON](../results/DirectedPolymer.referenceWalkCollisionProbabilityFromSites.json)

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.referenceWalkCollisionProbabilityFromSites
```

[Definition 13.5 · Collision Green function for two starting sites](../results/DirectedPolymer.referenceWalkCollisionGreenFunctionFromSites.md) · [JSON](../results/DirectedPolymer.referenceWalkCollisionGreenFunctionFromSites.json)

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.referenceWalkCollisionGreenFunctionFromSites
```

[Definition 13.6 · Meeting count for paths of different lengths](../results/DirectedPolymer.pathCollisionLocalTimeFromSites.md) · [JSON](../results/DirectedPolymer.pathCollisionLocalTimeFromSites.json)

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.pathCollisionLocalTimeFromSites
```

[Definition 13.7 · Expectation under two independent polymer laws](../results/DirectedPolymer.polymerPairExpectation.md) · [JSON](../results/DirectedPolymer.polymerPairExpectation.json)

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.polymerPairExpectation
```

[Theorem 13.8 · Meeting probability via the transition law of the difference walk](../results/DirectedPolymer.referenceWalkCollisionProbabilityFromSites_identities_and_bound.md) · [JSON](../results/DirectedPolymer.referenceWalkCollisionProbabilityFromSites_identities_and_bound.json)

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.referenceWalkCollisionProbabilityFromSites_identities_and_bound
```

[Theorem 13.9 · Averaging a weighted expectation over a pair of polymer paths](../results/DirectedPolymer.normalizedPointToPlane_mul_polymerPairExpectation_lintegral.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlane_mul_polymerPairExpectation_lintegral.json)

```lean
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A2
#check DirectedPolymer.normalizedPointToPlane_mul_polymerPairExpectation_lintegral
```

[Theorem 13.1 · Mixed second moment for unequal durations](../results/DirectedPolymer.normalizedPointToPlane_mixed_second_moment.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlane_mixed_second_moment.json)

```lean
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A3
#check DirectedPolymer.normalizedPointToPlane_mixed_second_moment
```

[Theorem 13.10 · Spatial covariance of normalized partition functions at finite durations](../results/DirectedPolymer.normalizedPointToPlane_covariance.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlane_covariance.json)

```lean
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A4
#check DirectedPolymer.normalizedPointToPlane_covariance
```

## Long times and spatial averages

[Theorem 13.11 · Limiting spatial covariance and a finite-time error bound](../results/DirectedPolymer.normalizedPointToPlane_covariance_limit_and_error.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlane_covariance_limit_and_error.json)

```lean
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A5
#check DirectedPolymer.normalizedPointToPlane_covariance_limit_and_error
```

[Theorem 13.2 · Spatial covariance decay uniform over both durations](../results/DirectedPolymer.normalizedPointToPlane_covariance_tendsto_zero_uniformly.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlane_covariance_tendsto_zero_uniformly.json)

```lean
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A6
#check DirectedPolymer.normalizedPointToPlane_covariance_tendsto_zero_uniformly
```

[Theorem 13.12 · Mixed second moment for two starting distributions](../results/DirectedPolymer.normalizedPointToPlane_averaged_mixed_second_moment.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlane_averaged_mixed_second_moment.json)

```lean
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.A7
#check DirectedPolymer.normalizedPointToPlane_averaged_mixed_second_moment
```

[Theorem 13.13 · Renewal representation of the second moment](../results/DirectedPolymer.normalizedPointToPlane_second_moments_eq_renewal_sums.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlane_second_moments_eq_renewal_sums.json)

```lean
import DirectedPolymer.Frozen.RenewalMoments.M5_2
#check DirectedPolymer.normalizedPointToPlane_second_moments_eq_renewal_sums
```

[Theorem 13.14 · Transition-averaged mixed second moments and covariance](../results/DirectedPolymer.normalizedPointToPlane_transition_averaged_mixed_second_moment_and_covariance.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlane_transition_averaged_mixed_second_moment_and_covariance.json)

```lean
import DirectedPolymer.Frozen.TransitionAveragedMoments.M1
#check DirectedPolymer.normalizedPointToPlane_transition_averaged_mixed_second_moment_and_covariance
```

## Tilting by the number of meetings

[Theorem 13.15 · Criterion for a positive collision tilt](../results/DirectedPolymer.exists_positive_collision_tilt_iff.md) · [JSON](../results/DirectedPolymer.exists_positive_collision_tilt_iff.json)

```lean
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B1
#check DirectedPolymer.exists_positive_collision_tilt_iff
```

[Theorem 13.16 · Weighted exponential moments of the meeting count](../results/DirectedPolymer.normalizedPointToPlane_weighted_collision_exponential_moment_iSup.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlane_weighted_collision_exponential_moment_iSup.json)

```lean
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B2
#check DirectedPolymer.normalizedPointToPlane_weighted_collision_exponential_moment_iSup
```

[Theorem 13.17 · Exponential collision bound from a negative moment](../results/DirectedPolymer.polymer_collision_exponential_moment_le_of_inverse_moment.md) · [JSON](../results/DirectedPolymer.polymer_collision_exponential_moment_le_of_inverse_moment.json)

```lean
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B3
#check DirectedPolymer.polymer_collision_exponential_moment_le_of_inverse_moment
```

[Theorem 13.18 · Mean overlap bound from a logarithmic moment](../results/DirectedPolymer.expected_full_path_overlap_le_of_log_moment.md) · [JSON](../results/DirectedPolymer.expected_full_path_overlap_le_of_log_moment.json)

```lean
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B4
#check DirectedPolymer.expected_full_path_overlap_le_of_log_moment
```

[Theorem 13.19 · Lower bound on the expected full-path overlap](../results/DirectedPolymer.expected_full_path_overlap_ge_of_finite_second_moment.md) · [JSON](../results/DirectedPolymer.expected_full_path_overlap_ge_of_finite_second_moment.json)

```lean
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B5
#check DirectedPolymer.expected_full_path_overlap_ge_of_finite_second_moment
```

[Theorem 13.20 · Exponential collision and overlap bounds for Gaussian disorder](../results/DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian.md) · [JSON](../results/DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian.json)

```lean
import DirectedPolymer.Frozen.MixedSecondMomentsAndOverlap.B6
#check DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian
```

## Bounds for full-path overlap

[Theorem 13.21 · Uniform bound on minus the expected logarithm of the normalized partition function](../results/DirectedPolymer.neg_expected_log_normalizedPointToPlane_le_of_variance_mul_green_lt_one.md) · [JSON](../results/DirectedPolymer.neg_expected_log_normalizedPointToPlane_le_of_variance_mul_green_lt_one.json)

```lean
import DirectedPolymer.Frozen.FullPathOverlapSecondMomentRegime.C1
#check DirectedPolymer.neg_expected_log_normalizedPointToPlane_le_of_variance_mul_green_lt_one
```

[Theorem 13.22 · Explicit two-sided bounds on mean full-path overlap](../results/DirectedPolymer.expected_full_path_overlap_two_sided_of_variance_mul_green_lt_one.md) · [JSON](../results/DirectedPolymer.expected_full_path_overlap_two_sided_of_variance_mul_green_lt_one.json)

```lean
import DirectedPolymer.Frozen.FullPathOverlapSecondMomentRegime.C2
#check DirectedPolymer.expected_full_path_overlap_two_sided_of_variance_mul_green_lt_one
```

[Theorem 13.3 · Expected full-path overlap of order 1/N for a polymer of length N](../results/DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds.md) · [JSON](../results/DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds.json)

```lean
import DirectedPolymer.Frozen.FullPathOverlapSecondMomentRegime.C3
#check DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds
```

[Theorem 13.23 · Uniform exponential moments of the meeting count and its conditional mean](../results/DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap.md) · [JSON](../results/DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap.json)

```lean
import DirectedPolymer.Frozen.NegativeMomentsAndCollisions.C1
#check DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap
```

[Theorem 13.24 · Logarithmic bound on the conditional mean meeting count over all durations](../results/DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le.md) · [JSON](../results/DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le.json)

```lean
import DirectedPolymer.Frozen.NegativeMomentsAndCollisions.C2
#check DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le
```

## Conditional counts as the duration grows

[Theorem 13.25 · Almost sure convergence of the conditional mean meeting count](../results/DirectedPolymer.ae_tendsto_expected_collision_count_of_variance_mul_green_lt_one.md) · [JSON](../results/DirectedPolymer.ae_tendsto_expected_collision_count_of_variance_mul_green_lt_one.json)

```lean
import DirectedPolymer.Frozen.OverlapAndDowncrossing.A1
#check DirectedPolymer.ae_tendsto_expected_collision_count_of_variance_mul_green_lt_one
```

[Theorem 13.26 · Almost sure boundedness of the conditional mean meeting counts](../results/DirectedPolymer.ae_iSup_expected_collision_count_lt_top_of_variance_mul_green_lt_one.md) · [JSON](../results/DirectedPolymer.ae_iSup_expected_collision_count_lt_top_of_variance_mul_green_lt_one.json)

```lean
import DirectedPolymer.Frozen.OverlapAndDowncrossing.A2
#check DirectedPolymer.ae_iSup_expected_collision_count_lt_top_of_variance_mul_green_lt_one
```

[Theorem 13.27 · Exponential tail of the maximal conditional mean meeting count](../results/DirectedPolymer.measure_iSup_expected_collision_count_ge_le.md) · [JSON](../results/DirectedPolymer.measure_iSup_expected_collision_count_ge_le.json)

```lean
import DirectedPolymer.Frozen.OverlapAndDowncrossing.A3
#check DirectedPolymer.measure_iSup_expected_collision_count_ge_le
```

[Theorem 13.28 · Convergence in Lʳ of the conditional mean meeting count for every r > 0](../results/DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one.md) · [JSON](../results/DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one.json)

```lean
import DirectedPolymer.Frozen.OverlapAndDowncrossing.A4
#check DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one
```

## Related results from other topics

Each entry keeps its original number. Follow a title to read the assumptions and the full statement.

### Two walks and their meetings

- [Definition 1.42 · Probability that two walks meet again](../results/DirectedPolymer.referenceWalkMeetingProbability.md) · Paths and partition functions
- [Theorem 1.48 · Distribution of the total number of meetings](../results/DirectedPolymer.referenceWalk_total_collisions_geometric.md) · Paths and partition functions
- [Theorem 2.6 · Meeting probability via return at a fixed time](../results/DirectedPolymer.referenceWalkCollisionProbability_eq_difference_return_probability.md) · Random walks and collisions
- [Definition 4.5 · Meeting probability at a fixed time](../results/DirectedPolymer.referenceWalkCollisionProbability.md) · Second moments and convergence
- [Definition 4.6 · Collision Green function](../results/DirectedPolymer.referenceWalkCollisionGreenFunction.md) · Second moments and convergence
- [Theorem 4.10 · Second moment from the collision count](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_second_moment_eq_collision_moment.md) · Second moments and convergence
- [Theorem 5.17 · Conditional overlap as an expected fraction of meetings](../results/DirectedPolymer.conditionalOverlap_eq_polymer_expectation_of_path_overlap.md) · Free energy and critical points
- [Theorem 5.19 · Interval overlap of two independent polymer paths](../results/DirectedPolymer.expectedIntervalOverlap_eq_two_independent_polymer_paths.md) · Free energy and critical points

### Overlap and free energy in Gaussian disorder

- [Theorem 15.14 · Normalized finite-volume free energy as an overlap integral for Gaussian disorder](../results/DirectedPolymer.neg_normalizedFiniteFreeEnergy_eq_integral_overlap_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.15 · Limiting mean overlap for Gaussian disorder when the normalized free energy is differentiable](../results/DirectedPolymer.tendsto_expected_full_path_overlap_of_differentiable_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.16 · Quadratic lower bound on −F_N in terms of mean overlap for Gaussian disorder](../results/DirectedPolymer.expected_full_path_overlap_sq_le_neg_normalizedFiniteFreeEnergy_gaussian.md) · Site weights, Gaussian disorder and concentration

### Meetings in the infinite-volume limit

- [Theorem 16.14 · Almost sure convergence to the infinite-volume conditional mean meeting count](../results/DirectedPolymer.ae_tendsto_expected_collision_count_infiniteVolume.md) · Infinite-volume polymer measures
- [Theorem 16.15 · Uniform weighted bound on late meetings](../results/DirectedPolymer.weighted_expected_collision_count_tail_iSup.md) · Infinite-volume polymer measures
- [Theorem 16.16 · Weighted mean number of meetings in infinite volume](../results/DirectedPolymer.weighted_expected_collision_count_infiniteVolume.md) · Infinite-volume polymer measures
- [Theorem 16.17 · Tail bound on the maximal conditional mean number of late meetings](../results/DirectedPolymer.measure_iSup_expected_collision_count_tail_ge_le.md) · Infinite-volume polymer measures
- [Theorem 16.18 · Vanishing conditional mean of late meetings uniformly over terminal times](../results/DirectedPolymer.ae_tendsto_iSup_expected_collision_count_tail_zero.md) · Infinite-volume polymer measures
- [Theorem 16.19 · Almost sure convergence of visit probabilities in ℓ² over times and sites](../results/DirectedPolymer.ae_tendsto_polymerVisitProbability_sum_squared_error_zero.md) · Infinite-volume polymer measures

### Further reading

- [Theorem 16.3 · Convergence in mean in total variation, uniformly over initial segment lengths](../results/DirectedPolymer.polymerPrefixProbability_totalVariation_uniform.md) · Infinite-volume polymer measures
- [Theorem 14.6 · Vanishing expected full-path overlap in weak disorder](../results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_weakDisorder.md) · Delocalization and removal of a layer
