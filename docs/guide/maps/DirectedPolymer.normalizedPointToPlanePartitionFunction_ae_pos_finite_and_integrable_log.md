# Theorem 5.22 · Positivity and log integrability of the partition function — dependency map

[Interactive map](DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_pos_finite_and_integrable_log.html) · [Dependency data](DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_pos_finite_and_integrable_log.json) · [Theorem 5.22 · Positivity and log integrability of the partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_pos_finite_and_integrable_log.md)

## Using the theorem

```lean
import DirectedPolymer.FreeEnergy
#check DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_pos_finite_and_integrable_log
```

One import loads the prerequisites. For the free energy use integrable disorder and an admissible real β. The separate sum of moments of point-to-point partition functions uses a positive exponent.

With integrable disorder and admissible β, almost surely Wₙ is positive and finite for every starting site and duration. Its logarithm is integrable for each fixed site and duration.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Positivity and integrability of the logarithm” uses “Positivity with a free endpoint”.

“Positivity and integrability of the logarithm” uses “Normalized partition function with a free endpoint”.

“Positivity and integrability of the logarithm” uses “Annealed free energy”.

## All indexed dependencies (16)

### Named in the type

- [Definition 1.3 · Normalized partition function with a free endpoint](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.14 · Gibbs weight at a single site](../results/DirectedPolymer.gibbsFactor.md) · definition · `DirectedPolymer.gibbsFactor` · [map](DirectedPolymer.gibbsFactor.md)
- [Definition 1.55 · Normalized partition function with a fixed endpoint](../results/DirectedPolymer.normalizedPointToPointPartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPointPartitionFunction` · [map](DirectedPolymer.normalizedPointToPointPartitionFunction.md)
- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

### Additional ingredients in the proof

- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)
- [Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · definition · `DirectedPolymer.annealedFreeEnergy` · [map](DirectedPolymer.annealedFreeEnergy.md)
- [Definition 1.54 · Field of normalized site weights](../results/DirectedPolymer.normalizedGibbsFactor.md) · definition · `DirectedPolymer.normalizedGibbsFactor` · [map](DirectedPolymer.normalizedGibbsFactor.md)
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Theorem 1.12 · Positivity of the point-to-plane partition function](../results/DirectedPolymer.pointToPlanePartitionFunction_pos.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_pos` · [map](DirectedPolymer.pointToPlanePartitionFunction_pos.md)
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum` · [map](DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)

## Used by (34)

### Second moments and convergence

- [Theorem 4.23 · Centered log partition function under normalization](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_eq_normalized.md) · theorem · `DirectedPolymer.log_pointToPlanePartitionFunction_centered_eq_normalized` · [map](DirectedPolymer.log_pointToPlanePartitionFunction_centered_eq_normalized.md)
- [Theorem 4.33 · Finite-volume free energy and predictive overlap](../results/DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds.md) · theorem · `DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds` · [map](DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds.md)
- [Theorem 4.24 · Exponential moment bound near zero for the centered log partition function](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le.md) · theorem · `DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le` · [map](DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le.md)
- [Theorem 4.26 · Expected maximum of absolute centered log partition functions](../results/DirectedPolymer.integral_max_abs_centered_log_pointToPlanePartitionFunction_le.md) · theorem · `DirectedPolymer.integral_max_abs_centered_log_pointToPlanePartitionFunction_le` · [map](DirectedPolymer.integral_max_abs_centered_log_pointToPlanePartitionFunction_le.md)
- [Theorem 4.34 · Uniform bounds on free energy via predictive overlap](../results/DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds_on_Icc.md) · theorem · `DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds_on_Icc` · [map](DirectedPolymer.normalizedFiniteFreeEnergy_predictiveEndpointOverlap_bounds_on_Icc.md)
- [Theorem 4.25 · Two-sided deviations of the log partition function](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_tail_le.md) · theorem · `DirectedPolymer.log_pointToPlanePartitionFunction_centered_tail_le` · [map](DirectedPolymer.log_pointToPlanePartitionFunction_centered_tail_le.md)

### Free energy and critical points

- [Theorem 5.35 · Convexity of finite-volume free energy before normalization](../results/DirectedPolymer.finiteFreeEnergy_convex.md) · theorem · `DirectedPolymer.finiteFreeEnergy_convex` · [map](DirectedPolymer.finiteFreeEnergy_convex.md)
- [Theorem 5.36 · Convexity of limiting free energy before normalization](../results/DirectedPolymer.freeEnergy_convex.md) · theorem · `DirectedPolymer.freeEnergy_convex` · [map](DirectedPolymer.freeEnergy_convex.md)
- [Theorem 5.33 · Limit of the unnormalized free energy](../results/DirectedPolymer.original_expected_log_partition_function_tendsto.md) · theorem · `DirectedPolymer.original_expected_log_partition_function_tendsto` · [map](DirectedPolymer.original_expected_log_partition_function_tendsto.md)
- [Theorem 5.39 · Continuity and uniform convergence of free energies](../results/DirectedPolymer.freeEnergy_continuous_and_tendstoUniformly.md) · theorem · `DirectedPolymer.freeEnergy_continuous_and_tendstoUniformly` · [map](DirectedPolymer.freeEnergy_continuous_and_tendstoUniformly.md)
- [Theorem 5.2 · Zero normalized free energy up to the critical point](../results/DirectedPolymer.normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature` · [map](DirectedPolymer.normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature.md)
- [Theorem 5.37 · Variation of finite-volume normalized free energy](../results/DirectedPolymer.normalizedFiniteFreeEnergy_sub_bounds.md) · theorem · `DirectedPolymer.normalizedFiniteFreeEnergy_sub_bounds` · [map](DirectedPolymer.normalizedFiniteFreeEnergy_sub_bounds.md)
- [Theorem 5.38 · Variation of limiting normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_sub_bounds.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_sub_bounds` · [map](DirectedPolymer.normalizedFreeEnergy_sub_bounds.md)

### Changes of measure and coarse graining

- [Theorem 7.3 · Negative normalized free energy implies strong disorder](../results/DirectedPolymer.strongDisorder_of_normalizedFreeEnergy_neg.md) · theorem · `DirectedPolymer.strongDisorder_of_normalizedFreeEnergy_neg` · [map](DirectedPolymer.strongDisorder_of_normalizedFreeEnergy_neg.md)
- [Theorem 7.44 · Weak disorder implies zero normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_eq_zero_of_weakDisorder.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_eq_zero_of_weakDisorder` · [map](DirectedPolymer.normalizedFreeEnergy_eq_zero_of_weakDisorder.md)

### Convex order and disorder phases

- [Theorem 11.15 · Comparison of normalized free energies by convex order](../results/DirectedPolymer.normalizedFreeEnergy_le_of_convexOrder.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_le_of_convexOrder` · [map](DirectedPolymer.normalizedFreeEnergy_le_of_convexOrder.md)

### Delocalization and removal of a layer

- [Theorem 14.15 · Finite-volume free energy bound via overlaps at successive durations](../results/DirectedPolymer.neg_normalizedFiniteFreeEnergy_le_average_expected_full_path_overlap_on_Icc.md) · theorem · `DirectedPolymer.neg_normalizedFiniteFreeEnergy_le_average_expected_full_path_overlap_on_Icc` · [map](DirectedPolymer.neg_normalizedFiniteFreeEnergy_le_average_expected_full_path_overlap_on_Icc.md)
- [Theorem 14.3 · Average endpoint overlap criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap` · [map](DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap.md)
- [Theorem 14.14 · One-layer loss and the overlap at that time](../results/DirectedPolymer.expected_log_partitionFunction_increment_le_expected_overlap_on_Icc.md) · theorem · `DirectedPolymer.expected_log_partitionFunction_increment_le_expected_overlap_on_Icc` · [map](DirectedPolymer.expected_log_partitionFunction_increment_le_expected_overlap_on_Icc.md)
- [Theorem 14.11 · Expected log of the normalized partition function after removing one layer](../results/DirectedPolymer.expected_log_partitionFunction_without_time_layer_ge.md) · theorem · `DirectedPolymer.expected_log_partitionFunction_without_time_layer_ge` · [map](DirectedPolymer.expected_log_partitionFunction_without_time_layer_ge.md)

### Site weights, Gaussian disorder and concentration

- [Theorem 15.16 · Quadratic lower bound on −F_N in terms of mean overlap for Gaussian disorder](../results/DirectedPolymer.expected_full_path_overlap_sq_le_neg_normalizedFiniteFreeEnergy_gaussian.md) · theorem · `DirectedPolymer.expected_full_path_overlap_sq_le_neg_normalizedFiniteFreeEnergy_gaussian` · [map](DirectedPolymer.expected_full_path_overlap_sq_le_neg_normalizedFiniteFreeEnergy_gaussian.md)
- [Theorem 15.2 · Derivative of normalized finite-volume free energy in Gaussian disorder](../results/DirectedPolymer.hasDerivAt_normalizedFiniteFreeEnergy_gaussian.md) · theorem · `DirectedPolymer.hasDerivAt_normalizedFiniteFreeEnergy_gaussian` · [map](DirectedPolymer.hasDerivAt_normalizedFiniteFreeEnergy_gaussian.md)
- [Theorem 15.3 · Explicit exponential moment bound for the centered log partition function](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le_explicit.md) · theorem · `DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le_explicit` · [map](DirectedPolymer.log_pointToPlanePartitionFunction_centered_exponential_moment_le_explicit.md)
- [Theorem 15.14 · Normalized finite-volume free energy as an overlap integral for Gaussian disorder](../results/DirectedPolymer.neg_normalizedFiniteFreeEnergy_eq_integral_overlap_gaussian.md) · theorem · `DirectedPolymer.neg_normalizedFiniteFreeEnergy_eq_integral_overlap_gaussian` · [map](DirectedPolymer.neg_normalizedFiniteFreeEnergy_eq_integral_overlap_gaussian.md)
- [Theorem 15.15 · Limiting mean overlap for Gaussian disorder when the normalized free energy is differentiable](../results/DirectedPolymer.tendsto_expected_full_path_overlap_of_differentiable_gaussian.md) · theorem · `DirectedPolymer.tendsto_expected_full_path_overlap_of_differentiable_gaussian` · [map](DirectedPolymer.tendsto_expected_full_path_overlap_of_differentiable_gaussian.md)
- [Theorem 15.18 · Vanishing mean maximal overlap on macroscopic intervals at zero normalized free energy for Gaussian disorder of positive variance and β ≠ 0](../results/DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian.md) · theorem · `DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian` · [map](DirectedPolymer.tendsto_expected_max_interval_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian.md)
- [Theorem 15.20 · Explicit bound on the expected maximum of absolute centered log partition functions](../results/DirectedPolymer.integral_max_abs_centered_log_pointToPlanePartitionFunction_le_explicit.md) · theorem · `DirectedPolymer.integral_max_abs_centered_log_pointToPlanePartitionFunction_le_explicit` · [map](DirectedPolymer.integral_max_abs_centered_log_pointToPlanePartitionFunction_le_explicit.md)
- [Theorem 15.19 · Explicit tail estimates for the centered log partition function](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_tail_le_explicit.md) · theorem · `DirectedPolymer.log_pointToPlanePartitionFunction_centered_tail_le_explicit` · [map](DirectedPolymer.log_pointToPlanePartitionFunction_centered_tail_le_explicit.md)
- [Theorem 15.17 · Vanishing mean overlap at zero normalized free energy for Gaussian disorder of positive variance and β ≠ 0](../results/DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian.md) · theorem · `DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian` · [map](DirectedPolymer.tendsto_expected_full_path_overlap_zero_of_normalizedFreeEnergy_eq_zero_gaussian.md)

### Changes of measure and negative free energy

- [Theorem 19.32 · Weak disorder at the critical inverse temperature for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature.md) · theorem · `DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature` · [map](DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature.md)
- [Theorem 19.2 · For β ≥ 0, normalized free energy is negative exactly above the weak-disorder threshold](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt` · [map](DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md)
- [Theorem 19.30 · Equivalence of strong and very strong disorder above the second-moment threshold](../results/DirectedPolymer.strongDisorder_iff_normalizedFreeEnergy_neg_of_l2CriticalInverseTemperature_lt.md) · theorem · `DirectedPolymer.strongDisorder_iff_normalizedFreeEnergy_neg_of_l2CriticalInverseTemperature_lt` · [map](DirectedPolymer.strongDisorder_iff_normalizedFreeEnergy_neg_of_l2CriticalInverseTemperature_lt.md)
- [Theorem 19.3 · Strong and very strong disorder for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md) · theorem · `DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg` · [map](DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md)
- [Theorem 19.31 · Weak disorder at criticality above the second-moment threshold](../results/DirectedPolymer.weakDisorder_at_criticalInverseTemperature_of_l2CriticalInverseTemperature_lt.md) · theorem · `DirectedPolymer.weakDisorder_at_criticalInverseTemperature_of_l2CriticalInverseTemperature_lt` · [map](DirectedPolymer.weakDisorder_at_criticalInverseTemperature_of_l2CriticalInverseTemperature_lt.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
