# Delocalization and removal of a layer

Compare the predictive endpoint, the endpoint of a polymer and a visit at an intermediate time. Track which supremum is taken before averaging over the disorder.

[Compare with the literature](../comparisons.html#topic-14) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Read in a browser](delocalization.html)

## Visit probabilities and overlap

[Theorem 14.3 · Average endpoint overlap criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap.md) · [JSON](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap.json)

```lean
import DirectedPolymer.Frozen.EndpointOverlapAndWeakDisorder.A5
#check DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap
```

[Theorem 14.4 · Weighted bound on the largest visit probability](../results/DirectedPolymer.integral_normalizedPointToPlane_mul_sup_polymerVisitProbability_le.md) · [JSON](../results/DirectedPolymer.integral_normalizedPointToPlane_mul_sup_polymerVisitProbability_le.json)

```lean
import DirectedPolymer.Frozen.EndpointOverlapAndWeakDisorder.B1
#check DirectedPolymer.integral_normalizedPointToPlane_mul_sup_polymerVisitProbability_le
```

[Theorem 14.1 · Delocalization in weak disorder via the expected supremum of visit probabilities](../results/DirectedPolymer.tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder.md) · [JSON](../results/DirectedPolymer.tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder.json)

```lean
import DirectedPolymer.Frozen.EndpointOverlapAndWeakDisorder.B2
#check DirectedPolymer.tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder
```

[Theorem 14.5 · Vanishing expected supremum of single-time overlap over terminal times in weak disorder with nonconstant normalized weights](../results/DirectedPolymer.tendsto_expected_sup_single_time_overlap_zero_of_weakDisorder.md) · [JSON](../results/DirectedPolymer.tendsto_expected_sup_single_time_overlap_zero_of_weakDisorder.json)

```lean
import DirectedPolymer.Frozen.EndpointOverlapAndWeakDisorder.B3
#check DirectedPolymer.tendsto_expected_sup_single_time_overlap_zero_of_weakDisorder
```

[Theorem 14.6 · Vanishing expected full-path overlap in weak disorder](../results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_weakDisorder.md) · [JSON](../results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_weakDisorder.json)

```lean
import DirectedPolymer.Frozen.EndpointOverlapAndWeakDisorder.B4
#check DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_weakDisorder
```

[Theorem 14.2 · Vanishing mean maximal overlap on macroscopic intervals in weak disorder](../results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_weakDisorder.md) · [JSON](../results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_weakDisorder.json)

```lean
import DirectedPolymer.Frozen.EndpointOverlapAndWeakDisorder.B5
#check DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_weakDisorder
```

[Theorem 14.7 · Vanishing mean overlap below the critical inverse temperature](../results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_lt_criticalInverseTemperature.md) · [JSON](../results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_lt_criticalInverseTemperature.json)

```lean
import DirectedPolymer.Frozen.CriticalInverseTemperature.C1
#check DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_lt_criticalInverseTemperature
```

[Theorem 14.8 · Vanishing mean maximal overlap on macroscopic intervals for 0 < β < β_c](../results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_lt_criticalInverseTemperature.md) · [JSON](../results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_lt_criticalInverseTemperature.json)

```lean
import DirectedPolymer.Frozen.CriticalInverseTemperature.C2
#check DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_lt_criticalInverseTemperature
```

## Removing and restoring a layer

[Theorem 14.9 · Visit probabilities after restoring a time layer](../results/DirectedPolymer.partitionFunction_ratio_and_polymerVisitProbability_restore_time_layer.md) · [JSON](../results/DirectedPolymer.partitionFunction_ratio_and_polymerVisitProbability_restore_time_layer.json)

```lean
import DirectedPolymer.Frozen.OverlapAndLayerRemoval.B1
#check DirectedPolymer.partitionFunction_ratio_and_polymerVisitProbability_restore_time_layer
```

[Theorem 14.10 · Predictive endpoint law after removing the last layer](../results/DirectedPolymer.polymerVisitProbability_without_terminal_layer_eq_predictiveEndpointProbability.md) · [JSON](../results/DirectedPolymer.polymerVisitProbability_without_terminal_layer_eq_predictiveEndpointProbability.json)

```lean
import DirectedPolymer.Frozen.OverlapAndLayerRemoval.B2
#check DirectedPolymer.polymerVisitProbability_without_terminal_layer_eq_predictiveEndpointProbability
```

[Theorem 14.11 · Expected log of the normalized partition function after removing one layer](../results/DirectedPolymer.expected_log_partitionFunction_without_time_layer_ge.md) · [JSON](../results/DirectedPolymer.expected_log_partitionFunction_without_time_layer_ge.json)

```lean
import DirectedPolymer.Frozen.OverlapAndLayerRemoval.B3
#check DirectedPolymer.expected_log_partitionFunction_without_time_layer_ge
```

[Theorem 14.12 · Overlap after reweighting a countable probability vector](../results/DirectedPolymer.expected_overlap_after_reweighting_ge.md) · [JSON](../results/DirectedPolymer.expected_overlap_after_reweighting_ge.json)

```lean
import DirectedPolymer.Frozen.OverlapAndLayerRemoval.B4
#check DirectedPolymer.expected_overlap_after_reweighting_ge
```

[Theorem 14.13 · Logarithmic loss of a weighted mean](../results/DirectedPolymer.weightedMean_neg_log_expectation_le_expected_overlap_on_Icc.md) · [JSON](../results/DirectedPolymer.weightedMean_neg_log_expectation_le_expected_overlap_on_Icc.json)

```lean
import DirectedPolymer.Frozen.OverlapAndLayerRemoval.B5
#check DirectedPolymer.weightedMean_neg_log_expectation_le_expected_overlap_on_Icc
```

[Theorem 14.14 · One-layer loss and the overlap at that time](../results/DirectedPolymer.expected_log_partitionFunction_increment_le_expected_overlap_on_Icc.md) · [JSON](../results/DirectedPolymer.expected_log_partitionFunction_increment_le_expected_overlap_on_Icc.json)

```lean
import DirectedPolymer.Frozen.OverlapAndLayerRemoval.B6
#check DirectedPolymer.expected_log_partitionFunction_increment_le_expected_overlap_on_Icc
```

[Theorem 14.15 · Finite-volume free energy bound via overlaps at successive durations](../results/DirectedPolymer.neg_normalizedFiniteFreeEnergy_le_average_expected_full_path_overlap_on_Icc.md) · [JSON](../results/DirectedPolymer.neg_normalizedFiniteFreeEnergy_le_average_expected_full_path_overlap_on_Icc.json)

```lean
import DirectedPolymer.Frozen.OverlapAndLayerRemoval.B7
#check DirectedPolymer.neg_normalizedFiniteFreeEnergy_le_average_expected_full_path_overlap_on_Icc
```

## Related results from other topics

Each entry keeps its original number. Follow a title to read the assumptions and the full statement.

### Endpoint overlap and the predictive distribution

- [Definition 4.27 · Predictive endpoint distribution](../results/DirectedPolymer.predictiveEndpointProbability.md) · Second moments and convergence
- [Definition 4.28 · Predictive endpoint overlap](../results/DirectedPolymer.predictiveEndpointOverlap.md) · Second moments and convergence
- [Theorem 4.30 · Partition function ratio after adding one layer](../results/DirectedPolymer.normalizedPointToPlane_ratio_eq_predictive_weighted_mean.md) · Second moments and convergence
- [Theorem 6.1 · Predictive and endpoint overlap at successive times](../results/DirectedPolymer.predictiveEndpointOverlap_comparison_with_endpointOverlap.md) · Visits and overlap
- [Theorem 6.4 · Almost sure summability of endpoint and predictive overlaps on the event W∞ > 0](../results/DirectedPolymer.summable_endpointOverlap_of_positive_partitionFunction_limit_ae.md) · Visits and overlap
- [Theorem 6.5 · Strong disorder and almost sure divergence of the endpoint overlap series](../results/DirectedPolymer.strongDisorder_iff_not_summable_endpointOverlap.md) · Visits and overlap
- [Definition 6.19 · Removal of one time layer](../results/DirectedPolymer.weightWithoutTimeLayer.md) · Visits and overlap

### Vanishing overlap

- [Theorem 13.3 · Expected full-path overlap of order 1/N for a polymer of length N](../results/DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds.md) · Spatial covariance and meetings of two paths
- [Theorem 15.17 · Vanishing mean overlap at zero normalized free energy for Gaussian disorder of positive variance and β ≠ 0](../results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 15.18 · Vanishing mean maximal overlap on macroscopic intervals at zero normalized free energy for Gaussian disorder of positive variance and β ≠ 0](../results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian.md) · Site weights, Gaussian disorder and concentration

### Further reading

- [Theorem 15.15 · Limiting mean overlap for Gaussian disorder when the normalized free energy is differentiable](../results/DirectedPolymer.tendsto_expected_full_path_overlap_of_differentiable_gaussian.md) · Site weights, Gaussian disorder and concentration
- [Theorem 16.1 · Existence of the infinite-volume polymer measure](../results/DirectedPolymer.exists_infiniteVolumePolymerMeasure.md) · Infinite-volume polymer measures
