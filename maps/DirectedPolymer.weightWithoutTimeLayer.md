# Definition 6.19 · Removal of one time layer — dependency map

[Interactive map](DirectedPolymer.weightWithoutTimeLayer.html) · [Dependency data](DirectedPolymer.weightWithoutTimeLayer.json) · [Definition 6.19 · Removal of one time layer](../results/DirectedPolymer.weightWithoutTimeLayer.md)

## Using the definition

```lean
import DirectedPolymer.OverlapAndLayerRemoval
#check DirectedPolymer.weightWithoutTimeLayer
```

One import loads the prerequisites. Fix any positive weights and a positive integer time.

At positive time k replace every site weight by one. At all other times keep the original weight. The number and order of the walk increments stay fixed.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Removing one time layer” uses “Sites in the integer lattice”.

## All indexed dependencies (1)

### Named in the type

- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

## Used by (12)

### Delocalization and removal of a layer

- [Theorem 14.4 · Weighted bound on the largest visit probability](../results/DirectedPolymer.integral_normalizedPointToPlane_mul_sup_polymerVisitProbability_le.md) · theorem · `DirectedPolymer.integral_normalizedPointToPlane_mul_sup_polymerVisitProbability_le` · [map](DirectedPolymer.integral_normalizedPointToPlane_mul_sup_polymerVisitProbability_le.md)
- [Theorem 14.15 · Finite-volume free energy bound via overlaps at successive durations](../results/DirectedPolymer.neg_normalizedFiniteFreeEnergy_le_average_expected_full_path_overlap_on_Icc.md) · theorem · `DirectedPolymer.neg_normalizedFiniteFreeEnergy_le_average_expected_full_path_overlap_on_Icc` · [map](DirectedPolymer.neg_normalizedFiniteFreeEnergy_le_average_expected_full_path_overlap_on_Icc.md)
- [Theorem 14.14 · One-layer loss and the overlap at that time](../results/DirectedPolymer.expected_log_partitionFunction_increment_le_expected_overlap_on_Icc.md) · theorem · `DirectedPolymer.expected_log_partitionFunction_increment_le_expected_overlap_on_Icc` · [map](DirectedPolymer.expected_log_partitionFunction_increment_le_expected_overlap_on_Icc.md)
- [Theorem 14.10 · Predictive endpoint law after removing the last layer](../results/DirectedPolymer.polymerVisitProbability_without_terminal_layer_eq_predictiveEndpointProbability.md) · theorem · `DirectedPolymer.polymerVisitProbability_without_terminal_layer_eq_predictiveEndpointProbability` · [map](DirectedPolymer.polymerVisitProbability_without_terminal_layer_eq_predictiveEndpointProbability.md)
- [Theorem 14.9 · Visit probabilities after restoring a time layer](../results/DirectedPolymer.partitionFunction_ratio_and_polymerVisitProbability_restore_time_layer.md) · theorem · `DirectedPolymer.partitionFunction_ratio_and_polymerVisitProbability_restore_time_layer` · [map](DirectedPolymer.partitionFunction_ratio_and_polymerVisitProbability_restore_time_layer.md)
- [Theorem 14.11 · Expected log of the normalized partition function after removing one layer](../results/DirectedPolymer.expected_log_partitionFunction_without_time_layer_ge.md) · theorem · `DirectedPolymer.expected_log_partitionFunction_without_time_layer_ge` · [map](DirectedPolymer.expected_log_partitionFunction_without_time_layer_ge.md)
- [Theorem 14.6 · Vanishing expected full-path overlap in weak disorder](../results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_weakDisorder.md) · theorem · `DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_weakDisorder` · [map](DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_weakDisorder.md)
- [Theorem 14.2 · Vanishing mean maximal overlap on macroscopic intervals in weak disorder](../results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_weakDisorder.md) · theorem · `DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_weakDisorder` · [map](DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_weakDisorder.md)
- [Theorem 14.1 · Delocalization in weak disorder via the expected supremum of visit probabilities](../results/DirectedPolymer.tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder.md) · theorem · `DirectedPolymer.tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder` · [map](DirectedPolymer.tendsto_integral_sup_polymerVisitProbability_zero_of_weakDisorder.md)
- [Theorem 14.7 · Vanishing mean overlap below the critical inverse temperature](../results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_lt_criticalInverseTemperature.md) · theorem · `DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_lt_criticalInverseTemperature` · [map](DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_lt_criticalInverseTemperature.md)
- [Theorem 14.8 · Vanishing mean maximal overlap on macroscopic intervals for 0 < β < β_c](../results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_lt_criticalInverseTemperature.md) · theorem · `DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_lt_criticalInverseTemperature` · [map](DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_lt_criticalInverseTemperature.md)
- [Theorem 14.5 · Vanishing expected supremum of single-time overlap over terminal times in weak disorder with nonconstant normalized weights](../results/DirectedPolymer.tendsto_expected_sup_single_time_overlap_zero_of_weakDisorder.md) · theorem · `DirectedPolymer.tendsto_expected_sup_single_time_overlap_zero_of_weakDisorder` · [map](DirectedPolymer.tendsto_expected_sup_single_time_overlap_zero_of_weakDisorder.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
