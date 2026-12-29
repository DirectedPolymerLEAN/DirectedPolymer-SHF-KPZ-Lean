# Paths and partition functions

Choose the terminal condition, normalize a path weight or find the law of the endpoint.

[Compare with the literature](../comparisons.html#topic-1) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Read in a browser](paths.html)

## Reference paths and weights

[Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · [JSON](../results/DirectedPolymer.LatticeSite.json)

```lean
import DirectedPolymer
#check DirectedPolymer.LatticeSite
```

[Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · [JSON](../results/DirectedPolymer.PathIncrements.json)

```lean
import DirectedPolymer
#check DirectedPolymer.PathIncrements
```

[Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · [JSON](../results/DirectedPolymer.pathPosition.json)

```lean
import DirectedPolymer
#check DirectedPolymer.pathPosition
```

[Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · [JSON](../results/DirectedPolymer.referencePathProbability.json)

```lean
import DirectedPolymer
#check DirectedPolymer.referencePathProbability
```

[Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · [JSON](../results/DirectedPolymer.pathWeight.json)

```lean
import DirectedPolymer
#check DirectedPolymer.pathWeight
```

[Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · [JSON](../results/DirectedPolymer.unnormalizedPolymerWeight.json)

```lean
import DirectedPolymer
#check DirectedPolymer.unnormalizedPolymerWeight
```

## Two terminal conditions

[Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · [JSON](../results/DirectedPolymer.pointToPointPartitionFunction.json)

```lean
import DirectedPolymer
#check DirectedPolymer.pointToPointPartitionFunction
```

[Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · [JSON](../results/DirectedPolymer.pointToPlanePartitionFunction.json)

```lean
import DirectedPolymer
#check DirectedPolymer.pointToPlanePartitionFunction
```

[Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · [JSON](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.json)

```lean
import DirectedPolymer
#check DirectedPolymer.pointToPlanePartitionFunction_eq_tsum
```

[Theorem 1.12 · Positivity of the point-to-plane partition function](../results/DirectedPolymer.pointToPlanePartitionFunction_pos.md) · [JSON](../results/DirectedPolymer.pointToPlanePartitionFunction_pos.json)

```lean
import DirectedPolymer
#check DirectedPolymer.pointToPlanePartitionFunction_pos
```

[Definition 1.13 · Polymer measure on paths](../results/DirectedPolymer.polymerMeasure.md) · [JSON](../results/DirectedPolymer.polymerMeasure.json)

```lean
import DirectedPolymer
#check DirectedPolymer.polymerMeasure
```

## Gibbs weights and finite support

[Definition 1.14 · Gibbs weight at a single site](../results/DirectedPolymer.gibbsFactor.md) · [JSON](../results/DirectedPolymer.gibbsFactor.json)

```lean
import DirectedPolymer
#check DirectedPolymer.gibbsFactor
```

[Definition 1.15 · Simple symmetric increment law](../results/DirectedPolymer.simpleSymmetricStepDistribution.md) · [JSON](../results/DirectedPolymer.simpleSymmetricStepDistribution.json)

```lean
import DirectedPolymer.FiniteVolume
#check DirectedPolymer.simpleSymmetricStepDistribution
```

[Theorem 1.16 · Finiteness of the point-to-plane partition function for finitely supported steps](../results/DirectedPolymer.pointToPlanePartitionFunction_ne_top_of_finite_support.md) · [JSON](../results/DirectedPolymer.pointToPlanePartitionFunction_ne_top_of_finite_support.json)

```lean
import DirectedPolymer.FiniteVolume
#check DirectedPolymer.pointToPlanePartitionFunction_ne_top_of_finite_support
```

[Theorem 1.17 · Finiteness of the point-to-point partition function for finitely supported steps](../results/DirectedPolymer.pointToPointPartitionFunction_ne_top_of_finite_support.md) · [JSON](../results/DirectedPolymer.pointToPointPartitionFunction_ne_top_of_finite_support.json)

```lean
import DirectedPolymer.FiniteVolume
#check DirectedPolymer.pointToPointPartitionFunction_ne_top_of_finite_support
```

## Cutting and conditioning a path

[Theorem 1.18 · Point-to-point partition function at zero duration](../results/DirectedPolymer.pointToPointPartitionFunction_zero_duration.md) · [JSON](../results/DirectedPolymer.pointToPointPartitionFunction_zero_duration.json)

```lean
import DirectedPolymer.FiniteVolume.Identities
#check DirectedPolymer.pointToPointPartitionFunction_zero_duration
```

[Theorem 1.19 · Point-to-plane partition function at zero duration](../results/DirectedPolymer.pointToPlanePartitionFunction_zero_duration.md) · [JSON](../results/DirectedPolymer.pointToPlanePartitionFunction_zero_duration.json)

```lean
import DirectedPolymer.FiniteVolume.Identities
#check DirectedPolymer.pointToPlanePartitionFunction_zero_duration
```

[Theorem 1.20 · Concatenation with fixed endpoints](../results/DirectedPolymer.pointToPointPartitionFunction_concatenation.md) · [JSON](../results/DirectedPolymer.pointToPointPartitionFunction_concatenation.json)

```lean
import DirectedPolymer.FiniteVolume.Identities
#check DirectedPolymer.pointToPointPartitionFunction_concatenation
```

[Theorem 1.21 · Concatenation with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction_concatenation.md) · [JSON](../results/DirectedPolymer.pointToPlanePartitionFunction_concatenation.json)

```lean
import DirectedPolymer.FiniteVolume.Identities
#check DirectedPolymer.pointToPlanePartitionFunction_concatenation
```

[Theorem 1.2 · Endpoint distribution of a finite polymer](../results/DirectedPolymer.polymerMeasure_endpoint_probability.md) · [JSON](../results/DirectedPolymer.polymerMeasure_endpoint_probability.json)

```lean
import DirectedPolymer.FiniteVolume.Identities
#check DirectedPolymer.polymerMeasure_endpoint_probability
```

## Changing one site weight

[Definition 1.22 · Partition function with a terminal condition](../results/DirectedPolymer.partitionFunctionWithTerminalCondition.md) · [JSON](../results/DirectedPolymer.partitionFunctionWithTerminalCondition.json)

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.partitionFunctionWithTerminalCondition
```

[Definition 1.23 · Polymer law with a terminal condition](../results/DirectedPolymer.polymerMeasureWithTerminalCondition.md) · [JSON](../results/DirectedPolymer.polymerMeasureWithTerminalCondition.json)

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.polymerMeasureWithTerminalCondition
```

[Theorem 1.24 · Effect of one site weight on the partition function](../results/DirectedPolymer.partitionFunction_mul_site_weight.md) · [JSON](../results/DirectedPolymer.partitionFunction_mul_site_weight.json)

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.partitionFunction_mul_site_weight
```

[Theorem 1.25 · Effect of one site weight on a polymer expectation](../results/DirectedPolymer.polymerExpectation_mul_site_weight.md) · [JSON](../results/DirectedPolymer.polymerExpectation_mul_site_weight.json)

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.polymerExpectation_mul_site_weight
```

## Differentiating at a single site

[Theorem 1.26 · Visit probability after changing the disorder at one site](../results/DirectedPolymer.polymerVisitProbability_update_site_from_zero.md) · [JSON](../results/DirectedPolymer.polymerVisitProbability_update_site_from_zero.json)

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.polymerVisitProbability_update_site_from_zero
```

[Theorem 1.27 · Single-site derivative of the log partition function](../results/DirectedPolymer.hasDerivAt_log_partitionFunction_update_site.md) · [JSON](../results/DirectedPolymer.hasDerivAt_log_partitionFunction_update_site.json)

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.hasDerivAt_log_partitionFunction_update_site
```

[Theorem 1.28 · Single-site derivative of a polymer expectation](../results/DirectedPolymer.hasDerivAt_polymerExpectation_update_site.md) · [JSON](../results/DirectedPolymer.hasDerivAt_polymerExpectation_update_site.json)

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.hasDerivAt_polymerExpectation_update_site
```

[Theorem 1.29 · Squared derivatives of the log partition function and visit probabilities](../results/DirectedPolymer.sum_sq_deriv_log_partitionFunction_eq_sum_sq_visit.md) · [JSON](../results/DirectedPolymer.sum_sq_deriv_log_partitionFunction_eq_sum_sq_visit.json)

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.sum_sq_deriv_log_partitionFunction_eq_sum_sq_visit
```

[Theorem 1.30 · Squared derivatives of the log partition function and expected interval overlap](../results/DirectedPolymer.sum_sq_deriv_log_pointToPlane_eq_expectedIntervalOverlap.md) · [JSON](../results/DirectedPolymer.sum_sq_deriv_log_pointToPlane_eq_expectedIntervalOverlap.json)

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.sum_sq_deriv_log_pointToPlane_eq_expectedIntervalOverlap
```

## Transitions in each direction

[Definition 1.31 · Forward polymer transition probabilities](../results/DirectedPolymer.forwardPolymerTransitionProbability.md) · [JSON](../results/DirectedPolymer.forwardPolymerTransitionProbability.json)

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.forwardPolymerTransitionProbability
```

[Definition 1.32 · Backward polymer transition probabilities](../results/DirectedPolymer.backwardPolymerTransitionProbability.md) · [JSON](../results/DirectedPolymer.backwardPolymerTransitionProbability.json)

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.backwardPolymerTransitionProbability
```

[Theorem 1.33 · Forward Markov property of the polymer](../results/DirectedPolymer.polymerMeasure_future_given_past.md) · [JSON](../results/DirectedPolymer.polymerMeasure_future_given_past.json)

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.polymerMeasure_future_given_past
```

[Theorem 1.34 · Backward Markov property of the polymer](../results/DirectedPolymer.polymerMeasure_past_given_future.md) · [JSON](../results/DirectedPolymer.polymerMeasure_past_given_future.json)

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.polymerMeasure_past_given_future
```

[Theorem 1.35 · Forward transitions from partition functions](../results/DirectedPolymer.forwardPolymerTransitionProbability_eq_partition_function_ratio.md) · [JSON](../results/DirectedPolymer.forwardPolymerTransitionProbability_eq_partition_function_ratio.json)

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.forwardPolymerTransitionProbability_eq_partition_function_ratio
```

[Theorem 1.36 · One-step forward polymer transition](../results/DirectedPolymer.forwardPolymerTransitionProbability_one_step.md) · [JSON](../results/DirectedPolymer.forwardPolymerTransitionProbability_one_step.json)

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.forwardPolymerTransitionProbability_one_step
```

[Theorem 1.37 · One-step backward polymer transition](../results/DirectedPolymer.backwardPolymerTransitionProbability_one_step.md) · [JSON](../results/DirectedPolymer.backwardPolymerTransitionProbability_one_step.json)

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.backwardPolymerTransitionProbability_one_step
```

[Theorem 1.38 · Composition of forward polymer transitions](../results/DirectedPolymer.forwardPolymerTransitionProbability_chapmanKolmogorov.md) · [JSON](../results/DirectedPolymer.forwardPolymerTransitionProbability_chapmanKolmogorov.json)

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.forwardPolymerTransitionProbability_chapmanKolmogorov
```

[Theorem 1.39 · Composition of backward polymer transitions](../results/DirectedPolymer.backwardPolymerTransitionProbability_chapmanKolmogorov.md) · [JSON](../results/DirectedPolymer.backwardPolymerTransitionProbability_chapmanKolmogorov.json)

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.backwardPolymerTransitionProbability_chapmanKolmogorov
```

## Returning and meeting

[Definition 1.40 · First return probability at a fixed time](../results/DirectedPolymer.referenceWalkFirstReturnProbability.md) · [JSON](../results/DirectedPolymer.referenceWalkFirstReturnProbability.json)

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.referenceWalkFirstReturnProbability
```

[Definition 1.41 · Probability of return to the origin](../results/DirectedPolymer.referenceWalkReturnProbability.md) · [JSON](../results/DirectedPolymer.referenceWalkReturnProbability.json)

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.referenceWalkReturnProbability
```

[Definition 1.42 · Probability that two walks meet again](../results/DirectedPolymer.referenceWalkMeetingProbability.md) · [JSON](../results/DirectedPolymer.referenceWalkMeetingProbability.json)

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.referenceWalkMeetingProbability
```

[Theorem 1.43 · First return decomposition](../results/DirectedPolymer.referenceWalk_first_return_renewal.md) · [JSON](../results/DirectedPolymer.referenceWalk_first_return_renewal.json)

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.referenceWalk_first_return_renewal
```

[Theorem 1.44 · First meeting and first return of the difference walk](../results/DirectedPolymer.referenceWalkFirstReturnProbability_differenceStepDistribution.md) · [JSON](../results/DirectedPolymer.referenceWalkFirstReturnProbability_differenceStepDistribution.json)

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.referenceWalkFirstReturnProbability_differenceStepDistribution
```

[Theorem 1.45 · Meeting probability via the difference walk](../results/DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability.md) · [JSON](../results/DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability.json)

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability
```

[Theorem 1.46 · Meeting probability for simple symmetric walks](../results/DirectedPolymer.referenceWalkMeetingProbability_simpleSymmetric_eq_return_probability.md) · [JSON](../results/DirectedPolymer.referenceWalkMeetingProbability_simpleSymmetric_eq_return_probability.json)

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.referenceWalkMeetingProbability_simpleSymmetric_eq_return_probability
```

## The total number of meetings

[Theorem 1.47 · Limiting tail probabilities for the number of meetings](../results/DirectedPolymer.tendsto_referenceWalk_collision_probabilities.md) · [JSON](../results/DirectedPolymer.tendsto_referenceWalk_collision_probabilities.json)

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.tendsto_referenceWalk_collision_probabilities
```

[Theorem 1.48 · Distribution of the total number of meetings](../results/DirectedPolymer.referenceWalk_total_collisions_geometric.md) · [JSON](../results/DirectedPolymer.referenceWalk_total_collisions_geometric.json)

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.referenceWalk_total_collisions_geometric
```

[Theorem 1.49 · Expected number of meetings from the probability of meeting again](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_eq_meeting_probability_div.md) · [JSON](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_eq_meeting_probability_div.json)

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.referenceWalkCollisionGreenFunction_eq_meeting_probability_div
```

## Equivalent second-moment criteria

[Theorem 1.50 · Second-moment criterion via the meeting probability](../results/DirectedPolymer.normalizedPointToPlane_second_moment_iff_meeting_probability.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlane_second_moment_iff_meeting_probability.json)

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.normalizedPointToPlane_second_moment_iff_meeting_probability
```

[Theorem 1.51 · Second-moment criterion via exponential moments](../results/DirectedPolymer.normalizedPointToPlane_second_moment_iff_exp_mul_meeting_probability.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlane_second_moment_iff_exp_mul_meeting_probability.json)

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.normalizedPointToPlane_second_moment_iff_exp_mul_meeting_probability
```

## Normalization

[Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · [JSON](../results/DirectedPolymer.annealedFreeEnergy.json)

```lean
import DirectedPolymer.RandomEnvironment
#check DirectedPolymer.annealedFreeEnergy
```

[Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · [JSON](../results/DirectedPolymer.normalizedDisorderWeight.json)

```lean
import DirectedPolymer.RandomEnvironment
#check DirectedPolymer.normalizedDisorderWeight
```

[Definition 1.54 · Field of normalized site weights](../results/DirectedPolymer.normalizedGibbsFactor.md) · [JSON](../results/DirectedPolymer.normalizedGibbsFactor.json)

```lean
import DirectedPolymer.RandomEnvironment
#check DirectedPolymer.normalizedGibbsFactor
```

[Definition 1.55 · Normalized partition function with a fixed endpoint](../results/DirectedPolymer.normalizedPointToPointPartitionFunction.md) · [JSON](../results/DirectedPolymer.normalizedPointToPointPartitionFunction.json)

```lean
import DirectedPolymer.RandomEnvironment
#check DirectedPolymer.normalizedPointToPointPartitionFunction
```

[Definition 1.3 · Normalized partition function with a free endpoint](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.json)

```lean
import DirectedPolymer.RandomEnvironment
#check DirectedPolymer.normalizedPointToPlanePartitionFunction
```

## The reference law and the field

[Definition 1.56 · Transition probability of the reference walk](../results/DirectedPolymer.referenceWalkTransitionProbability.md) · [JSON](../results/DirectedPolymer.referenceWalkTransitionProbability.json)

```lean
import DirectedPolymer.RandomEnvironment
#check DirectedPolymer.referenceWalkTransitionProbability
```

[Definition 1.57 · Disorder filtration](../results/DirectedPolymer.disorderFiltration.md) · [JSON](../results/DirectedPolymer.disorderFiltration.json)

```lean
import DirectedPolymer.RandomEnvironment
#check DirectedPolymer.disorderFiltration
```

[Theorem 1.58 · Mean of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_mean_one.md) · [JSON](../results/DirectedPolymer.normalizedDisorderWeight_mean_one.json)

```lean
import DirectedPolymer.RandomEnvironment
#check DirectedPolymer.normalizedDisorderWeight_mean_one
```

[Theorem 1.59 · Partition functions with normalized site weights](../results/DirectedPolymer.normalizedPartitionFunctions_eq_partitionFunctions_with_normalized_weights.md) · [JSON](../results/DirectedPolymer.normalizedPartitionFunctions_eq_partitionFunctions_with_normalized_weights.json)

```lean
import DirectedPolymer.RandomEnvironment
#check DirectedPolymer.normalizedPartitionFunctions_eq_partitionFunctions_with_normalized_weights
```

## First moments and martingales

[Theorem 1.60 · Mean normalized point-to-plane partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.json)

```lean
import DirectedPolymer.RandomEnvironment
#check DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment
```

[Theorem 1.61 · Mean normalized point-to-point partition function](../results/DirectedPolymer.normalizedPointToPointPartitionFunction_first_moment.md) · [JSON](../results/DirectedPolymer.normalizedPointToPointPartitionFunction_first_moment.json)

```lean
import DirectedPolymer.RandomEnvironment
#check DirectedPolymer.normalizedPointToPointPartitionFunction_first_moment
```

[Theorem 1.62 · Martingale property of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property.json)

```lean
import DirectedPolymer.RandomEnvironment
#check DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property
```

[Theorem 1.63 · Real-valued martingale version of the normalized partition function](../results/DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction.md) · [JSON](../results/DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction.json)

```lean
import DirectedPolymer.RandomEnvironment
#check DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction
```

## Related results from other topics

Each entry keeps its original number. Follow a title to read the assumptions and the full statement.

### Finite paths and bridges

- [Theorem 6.3 · Polymer bridge by conditioning on the endpoint](../results/DirectedPolymer.polymerMeasure_filter_endpoint_eq_pointToPointPolymerMeasure.md) · Visits and overlap
- [Definition 6.7 · Polymer bridge between two specified sites](../results/DirectedPolymer.pointToPointPolymerMeasure.md) · Visits and overlap
- [Theorem 6.12 · Reachable endpoints and positivity of the partition function](../results/DirectedPolymer.pointToPointPartitionFunction_pos_iff.md) · Visits and overlap
- [Theorem 6.13 · Probability of a path under a polymer bridge](../results/DirectedPolymer.pointToPointPolymerMeasure_apply.md) · Visits and overlap
- [Theorem 6.14 · One-time marginal of a polymer bridge](../results/DirectedPolymer.pointToPointPolymerMeasure_position.md) · Visits and overlap
- [Theorem 6.15 · Two-time marginal of a polymer with a free endpoint](../results/DirectedPolymer.polymerMeasure_two_positions.md) · Visits and overlap
- [Theorem 6.16 · Conditional independence of three polymer segments](../results/DirectedPolymer.polymerMeasure_filter_two_positions.md) · Visits and overlap
- [Theorem 6.17 · Conditional independence of three bridge segments](../results/DirectedPolymer.pointToPointPolymerMeasure_filter_two_positions.md) · Visits and overlap
- [Theorem 6.18 · Bridge law of a segment given the exterior](../results/DirectedPolymer.pathSegmentIncrements_given_exterior.md) · Visits and overlap
- [Theorem 16.12 · Finite-volume initial segment probability as a partition function ratio](../results/DirectedPolymer.polymerPrefixProbability_eq_partition_function_ratio.md) · Infinite-volume polymer measures

### Visit probabilities and changes to one layer

- [Definition 5.11 · Polymer visit probability](../results/DirectedPolymer.polymerVisitProbability.md) · Free energy and critical points
- [Theorem 5.15 · Visit probability from two partition functions](../results/DirectedPolymer.polymerVisitProbability_eq_partition_function_ratio.md) · Free energy and critical points
- [Definition 6.19 · Removal of one time layer](../results/DirectedPolymer.weightWithoutTimeLayer.md) · Visits and overlap
- [Theorem 14.9 · Visit probabilities after restoring a time layer](../results/DirectedPolymer.partitionFunction_ratio_and_polymerVisitProbability_restore_time_layer.md) · Delocalization and removal of a layer

### Expansions and comparison of partition functions

- [Theorem 18.2 · Polynomial chaos expansion of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.md) · Polynomial chaos and the polymer expansion
- [Theorem 11.12 · Convex order from normalized site weights to normalized partition functions](../results/DirectedPolymer.convexOrder_of_normalizedDisorderWeight.md) · Convex order and disorder phases
- [Theorem 11.13 · Convex order of normalized partition functions under convolution of step laws](../results/DirectedPolymer.convexOrder_of_convolution.md) · Convex order and disorder phases

### Further reading

- [Definition 8.1 · Ratio of the log moment generating function to its argument](../results/Critical2DKPZ.logMGFRatio.md) · Gaussian disorder and logarithms
