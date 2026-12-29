# Visits and overlap

Compare endpoint and predictive overlap, choose a path of high overlap or condition on a bridge.

[Compare with the literature](../comparisons.html#topic-6) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Read in a browser](overlap.html)

## Endpoint and predictive overlaps

[Theorem 6.1 · Predictive and endpoint overlap at successive times](../results/DirectedPolymer.predictiveEndpointOverlap_comparison_with_endpointOverlap.md) · [JSON](../results/DirectedPolymer.predictiveEndpointOverlap_comparison_with_endpointOverlap.json)

```lean
import DirectedPolymer.EndpointOverlapAndWeakDisorder
#check DirectedPolymer.predictiveEndpointOverlap_comparison_with_endpointOverlap
```

[Theorem 6.4 · Almost sure summability of endpoint and predictive overlaps on the event W∞ > 0](../results/DirectedPolymer.summable_endpointOverlap_of_positive_partitionFunction_limit_ae.md) · [JSON](../results/DirectedPolymer.summable_endpointOverlap_of_positive_partitionFunction_limit_ae.json)

```lean
import DirectedPolymer.EndpointOverlapAndWeakDisorder
#check DirectedPolymer.summable_endpointOverlap_of_positive_partitionFunction_limit_ae
```

[Theorem 6.5 · Strong disorder and almost sure divergence of the endpoint overlap series](../results/DirectedPolymer.strongDisorder_iff_not_summable_endpointOverlap.md) · [JSON](../results/DirectedPolymer.strongDisorder_iff_not_summable_endpointOverlap.json)

```lean
import DirectedPolymer.EndpointOverlapAndWeakDisorder
#check DirectedPolymer.strongDisorder_iff_not_summable_endpointOverlap
```

[Theorem 6.6 · Cumulative predictive overlap and the negative logarithm of Wₙ](../results/DirectedPolymer.neg_log_normalizedPointToPlane_eventually_comparable_to_predictiveEndpointOverlap.md) · [JSON](../results/DirectedPolymer.neg_log_normalizedPointToPlane_eventually_comparable_to_predictiveEndpointOverlap.json)

```lean
import DirectedPolymer.EndpointOverlapAndWeakDisorder
#check DirectedPolymer.neg_log_normalizedPointToPlane_eventually_comparable_to_predictiveEndpointOverlap
```

## Locations of high overlap

[Definition 6.7 · Polymer bridge between two specified sites](../results/DirectedPolymer.pointToPointPolymerMeasure.md) · [JSON](../results/DirectedPolymer.pointToPointPolymerMeasure.json)

```lean
import DirectedPolymer.LocalizationAndBridges
#check DirectedPolymer.pointToPointPolymerMeasure
```

[Definition 6.8 · Increments of a path segment](../results/DirectedPolymer.pathSegmentIncrements.md) · [JSON](../results/DirectedPolymer.pathSegmentIncrements.json)

```lean
import DirectedPolymer.LocalizationAndBridges
#check DirectedPolymer.pathSegmentIncrements
```

[Theorem 6.9 · Maximal overlap for a countable path law](../results/DirectedPolymer.expected_overlap_bounds_for_path_law.md) · [JSON](../results/DirectedPolymer.expected_overlap_bounds_for_path_law.json)

```lean
import DirectedPolymer.LocalizationAndBridges
#check DirectedPolymer.expected_overlap_bounds_for_path_law
```

[Theorem 6.10 · Conditional overlap bound for a fixed path](../results/DirectedPolymer.conditionalOverlap_sq_le_expectedIntervalOverlap.md) · [JSON](../results/DirectedPolymer.conditionalOverlap_sq_le_expectedIntervalOverlap.json)

```lean
import DirectedPolymer.LocalizationAndBridges
#check DirectedPolymer.conditionalOverlap_sq_le_expectedIntervalOverlap
```

[Theorem 6.2 · Existence of a path with at least average overlap](../results/DirectedPolymer.exists_mem_support_expectedIntervalOverlap_le_conditionalOverlap.md) · [JSON](../results/DirectedPolymer.exists_mem_support_expectedIntervalOverlap_le_conditionalOverlap.json)

```lean
import DirectedPolymer.LocalizationAndBridges
#check DirectedPolymer.exists_mem_support_expectedIntervalOverlap_le_conditionalOverlap
```

[Theorem 6.11 · Expected interval overlap via maximal conditional overlap](../results/DirectedPolymer.expectedIntervalOverlap_bounds_by_iSup_conditionalOverlap.md) · [JSON](../results/DirectedPolymer.expectedIntervalOverlap_bounds_by_iSup_conditionalOverlap.json)

```lean
import DirectedPolymer.LocalizationAndBridges
#check DirectedPolymer.expectedIntervalOverlap_bounds_by_iSup_conditionalOverlap
```

## Conditioning and bridges

[Theorem 6.12 · Reachable endpoints and positivity of the partition function](../results/DirectedPolymer.pointToPointPartitionFunction_pos_iff.md) · [JSON](../results/DirectedPolymer.pointToPointPartitionFunction_pos_iff.json)

```lean
import DirectedPolymer.LocalizationAndBridges
#check DirectedPolymer.pointToPointPartitionFunction_pos_iff
```

[Theorem 6.13 · Probability of a path under a polymer bridge](../results/DirectedPolymer.pointToPointPolymerMeasure_apply.md) · [JSON](../results/DirectedPolymer.pointToPointPolymerMeasure_apply.json)

```lean
import DirectedPolymer.LocalizationAndBridges
#check DirectedPolymer.pointToPointPolymerMeasure_apply
```

[Theorem 6.3 · Polymer bridge by conditioning on the endpoint](../results/DirectedPolymer.polymerMeasure_filter_endpoint_eq_pointToPointPolymerMeasure.md) · [JSON](../results/DirectedPolymer.polymerMeasure_filter_endpoint_eq_pointToPointPolymerMeasure.json)

```lean
import DirectedPolymer.LocalizationAndBridges
#check DirectedPolymer.polymerMeasure_filter_endpoint_eq_pointToPointPolymerMeasure
```

[Theorem 6.14 · One-time marginal of a polymer bridge](../results/DirectedPolymer.pointToPointPolymerMeasure_position.md) · [JSON](../results/DirectedPolymer.pointToPointPolymerMeasure_position.json)

```lean
import DirectedPolymer.LocalizationAndBridges
#check DirectedPolymer.pointToPointPolymerMeasure_position
```

[Theorem 6.15 · Two-time marginal of a polymer with a free endpoint](../results/DirectedPolymer.polymerMeasure_two_positions.md) · [JSON](../results/DirectedPolymer.polymerMeasure_two_positions.json)

```lean
import DirectedPolymer.LocalizationAndBridges
#check DirectedPolymer.polymerMeasure_two_positions
```

[Theorem 6.16 · Conditional independence of three polymer segments](../results/DirectedPolymer.polymerMeasure_filter_two_positions.md) · [JSON](../results/DirectedPolymer.polymerMeasure_filter_two_positions.json)

```lean
import DirectedPolymer.LocalizationAndBridges
#check DirectedPolymer.polymerMeasure_filter_two_positions
```

[Theorem 6.17 · Conditional independence of three bridge segments](../results/DirectedPolymer.pointToPointPolymerMeasure_filter_two_positions.md) · [JSON](../results/DirectedPolymer.pointToPointPolymerMeasure_filter_two_positions.json)

```lean
import DirectedPolymer.LocalizationAndBridges
#check DirectedPolymer.pointToPointPolymerMeasure_filter_two_positions
```

[Theorem 6.18 · Bridge law of a segment given the exterior](../results/DirectedPolymer.pathSegmentIncrements_given_exterior.md) · [JSON](../results/DirectedPolymer.pathSegmentIncrements_given_exterior.json)

```lean
import DirectedPolymer.LocalizationAndBridges
#check DirectedPolymer.pathSegmentIncrements_given_exterior
```

## Removing a time layer

[Definition 6.19 · Removal of one time layer](../results/DirectedPolymer.weightWithoutTimeLayer.md) · [JSON](../results/DirectedPolymer.weightWithoutTimeLayer.json)

```lean
import DirectedPolymer.OverlapAndLayerRemoval
#check DirectedPolymer.weightWithoutTimeLayer
```

## Related results from other topics

Each entry keeps its original number. Follow a title to read the assumptions and the full statement.

### Endpoint law and visit probabilities

- [Theorem 1.2 · Endpoint distribution of a finite polymer](../results/DirectedPolymer.polymerMeasure_endpoint_probability.md) · Paths and partition functions
- [Theorem 1.26 · Visit probability after changing the disorder at one site](../results/DirectedPolymer.polymerVisitProbability_update_site_from_zero.md) · Paths and partition functions
- [Theorem 1.29 · Squared derivatives of the log partition function and visit probabilities](../results/DirectedPolymer.sum_sq_deriv_log_partitionFunction_eq_sum_sq_visit.md) · Paths and partition functions
- [Definition 5.11 · Polymer visit probability](../results/DirectedPolymer.polymerVisitProbability.md) · Free energy and critical points
- [Theorem 5.14 · Normalization of visit probabilities](../results/DirectedPolymer.polymerVisitProbability_normalization_and_bounds.md) · Free energy and critical points
- [Theorem 5.15 · Visit probability from two partition functions](../results/DirectedPolymer.polymerVisitProbability_eq_partition_function_ratio.md) · Free energy and critical points

### Overlap on time intervals

- [Theorem 1.30 · Squared derivatives of the log partition function and expected interval overlap](../results/DirectedPolymer.sum_sq_deriv_log_pointToPlane_eq_expectedIntervalOverlap.md) · Paths and partition functions
- [Definition 5.12 · Overlap with a fixed path](../results/DirectedPolymer.conditionalOverlap.md) · Free energy and critical points
- [Definition 5.13 · Expected overlap on a time interval](../results/DirectedPolymer.expectedIntervalOverlap.md) · Free energy and critical points
- [Theorem 5.16 · Bounds on conditional and expected interval overlap](../results/DirectedPolymer.conditionalOverlap_and_expectedIntervalOverlap_bounds.md) · Free energy and critical points
- [Theorem 5.17 · Conditional overlap as an expected fraction of meetings](../results/DirectedPolymer.conditionalOverlap_eq_polymer_expectation_of_path_overlap.md) · Free energy and critical points
- [Theorem 5.18 · Averaging the conditional overlap](../results/DirectedPolymer.tsum_polymerMeasure_mul_conditionalOverlap_eq_expectedIntervalOverlap.md) · Free energy and critical points
- [Theorem 5.19 · Interval overlap of two independent polymer paths](../results/DirectedPolymer.expectedIntervalOverlap_eq_two_independent_polymer_paths.md) · Free energy and critical points

### Predictive overlap and removal of a layer

- [Definition 4.27 · Predictive endpoint distribution](../results/DirectedPolymer.predictiveEndpointProbability.md) · Second moments and convergence
- [Definition 4.28 · Predictive endpoint overlap](../results/DirectedPolymer.predictiveEndpointOverlap.md) · Second moments and convergence
- [Theorem 4.29 · Normalization of the predictive endpoint distribution](../results/DirectedPolymer.predictiveEndpointProbability_normalization_and_overlap_bounds.md) · Second moments and convergence
- [Theorem 4.30 · Partition function ratio after adding one layer](../results/DirectedPolymer.normalizedPointToPlane_ratio_eq_predictive_weighted_mean.md) · Second moments and convergence
- [Theorem 4.33 · Finite-volume free energy and predictive overlap](../results/DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds.md) · Second moments and convergence
- [Theorem 4.34 · Uniform bounds on free energy via predictive overlap](../results/DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds_on_Icc.md) · Second moments and convergence
- [Theorem 14.9 · Visit probabilities after restoring a time layer](../results/DirectedPolymer.partitionFunction_ratio_and_polymerVisitProbability_restore_time_layer.md) · Delocalization and removal of a layer
- [Theorem 14.10 · Predictive endpoint law after removing the last layer](../results/DirectedPolymer.polymerVisitProbability_without_terminal_layer_eq_predictiveEndpointProbability.md) · Delocalization and removal of a layer
- [Theorem 14.14 · One-layer loss and the overlap at that time](../results/DirectedPolymer.expected_log_partitionFunction_increment_le_expected_overlap_on_Icc.md) · Delocalization and removal of a layer

### Bounds and limits for overlap and visit probabilities

- [Theorem 13.3 · Expected full-path overlap of order 1/N for a polymer of length N](../results/DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds.md) · Spatial covariance and meetings of two paths
- [Theorem 13.19 · Lower bound on the expected full-path overlap](../results/DirectedPolymer.expected_full_path_overlap_ge_of_finite_second_moment.md) · Spatial covariance and meetings of two paths
- [Theorem 13.22 · Explicit two-sided bounds on mean full-path overlap](../results/DirectedPolymer.expected_full_path_overlap_two_sided_of_variance_mul_green_lt_one.md) · Spatial covariance and meetings of two paths
- [Theorem 14.1 · Delocalization in weak disorder via the expected supremum of visit probabilities](../results/DirectedPolymer.tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder.md) · Delocalization and removal of a layer
- [Theorem 14.2 · Vanishing mean maximal overlap on macroscopic intervals in weak disorder](../results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_weakDisorder.md) · Delocalization and removal of a layer
- [Theorem 14.6 · Vanishing expected full-path overlap in weak disorder](../results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_weakDisorder.md) · Delocalization and removal of a layer
- [Theorem 16.13 · Almost sure convergence of visit probabilities at a fixed time](../results/DirectedPolymer.ae_tendsto_polymerVisitProbability_totalVariation.md) · Infinite-volume polymer measures
- [Theorem 16.19 · Almost sure convergence of visit probabilities in ℓ² over times and sites](../results/DirectedPolymer.ae_tendsto_polymerVisitProbability_sum_squared_error_zero.md) · Infinite-volume polymer measures
- [Theorem 15.17 · Vanishing mean overlap at zero normalized free energy for Gaussian disorder of positive variance and β ≠ 0](../results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.18 · Vanishing mean maximal overlap on macroscopic intervals at zero normalized free energy for Gaussian disorder of positive variance and β ≠ 0](../results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian.md) · Site weights, Gaussian disorder and concentration
