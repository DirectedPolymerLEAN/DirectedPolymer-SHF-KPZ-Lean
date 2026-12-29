# Theorem 14.3 · Average endpoint overlap criterion for negative normalized free energy — dependency map

[Interactive map](DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap.html) · [Dependency data](DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap.json) · [Theorem 14.3 · Average endpoint overlap criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.EndpointOverlapAndWeakDisorder.A5
#check DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap
```

One import loads the prerequisites. Fix the walk, starting site and admissible β. Require nonconstant normalized weights, a finite second moment of Y and a finite exponential moment of the disorder at −δβ for some 0 < δ ≤ 1.

Assume the normalized site weight Y differs from one with positive probability, E[Y²] < ∞ and E[exp(−δβω)] < ∞ for some 0 < δ ≤ 1. The disorder is then integrable. Almost surely, the normalized free energy is negative exactly when the average of I_n over n from 1 to N has positive lower limit as N grows. The same criterion holds for the average of R_(n,n).

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

Compare the logarithm with the accumulated predictive overlap, then use the limit of the logarithm per step. The relation between predictive and endpoint overlaps gives the endpoint criterion.

“Average endpoint overlap criterion for negative normalized free energy” uses “Convergence of the random logarithm per step”.

“Average endpoint overlap criterion for negative normalized free energy” shares an internal proof step with “Cumulative predictive overlap and the negative logarithm of Wₙ”. The public counterpart is outside the dependency count.

“Average endpoint overlap criterion for negative normalized free energy” shares an internal proof step with “Predictive and endpoint overlap at successive times”. The public counterpart is outside the dependency count.

“Convergence of the random logarithm per step” uses “Normalized limiting free energy”.

The internal step shared with “Cumulative predictive overlap and the negative logarithm of Wₙ” uses “One new time layer as a weighted mean”.

The internal step shared with “Cumulative predictive overlap and the negative logarithm of Wₙ” uses “Lower bound on minus the expected logarithm of a weighted mean”.

## All indexed dependencies (53)

### Named in the type

- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)
- [Definition 5.13 · Expected overlap on a time interval](../results/DirectedPolymer.expectedIntervalOverlap.md) · definition · `DirectedPolymer.expectedIntervalOverlap` · [map](DirectedPolymer.expectedIntervalOverlap.md)
- [Definition 1.14 · Gibbs weight at a single site](../results/DirectedPolymer.gibbsFactor.md) · definition · `DirectedPolymer.gibbsFactor` · [map](DirectedPolymer.gibbsFactor.md)
- [Definition 5.1 · Normalized limiting free energy](../results/DirectedPolymer.normalizedFreeEnergy.md) · definition · `DirectedPolymer.normalizedFreeEnergy` · [map](DirectedPolymer.normalizedFreeEnergy.md)
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Definition 4.28 · Predictive endpoint overlap](../results/DirectedPolymer.predictiveEndpointOverlap.md) · definition · `DirectedPolymer.predictiveEndpointOverlap` · [map](DirectedPolymer.predictiveEndpointOverlap.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Through terms in the type

- [Theorem 5.25 · Common limit of the expected logarithm of Wₙ per step](../results/DirectedPolymer.exists_unique_normalized_free_energy_limit.md) · theorem · `DirectedPolymer.exists_unique_normalized_free_energy_limit` · [map](DirectedPolymer.exists_unique_normalized_free_energy_limit.md)
- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Theorem 3.17 · Shift invariance of the disorder law](../results/DirectedPolymer.environmentShift_preserves_iid_law.md) · theorem · `DirectedPolymer.environmentShift_preserves_iid_law` · [map](DirectedPolymer.environmentShift_preserves_iid_law.md)
- [Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · definition · `DirectedPolymer.annealedFreeEnergy` · [map](DirectedPolymer.annealedFreeEnergy.md)
- [Definition 5.20 · Normalized finite-volume free energy](../results/DirectedPolymer.normalizedFiniteFreeEnergy.md) · definition · `DirectedPolymer.normalizedFiniteFreeEnergy` · [map](DirectedPolymer.normalizedFiniteFreeEnergy.md)
- [Definition 1.55 · Normalized partition function with a fixed endpoint](../results/DirectedPolymer.normalizedPointToPointPartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPointPartitionFunction` · [map](DirectedPolymer.normalizedPointToPointPartitionFunction.md)
- [Definition 1.3 · Normalized partition function with a free endpoint](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction.md)
- [Definition 1.54 · Field of normalized site weights](../results/DirectedPolymer.normalizedGibbsFactor.md) · definition · `DirectedPolymer.normalizedGibbsFactor` · [map](DirectedPolymer.normalizedGibbsFactor.md)
- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Theorem 1.12 · Positivity of the point-to-plane partition function](../results/DirectedPolymer.pointToPlanePartitionFunction_pos.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_pos` · [map](DirectedPolymer.pointToPlanePartitionFunction_pos.md)
- [Definition 4.27 · Predictive endpoint distribution](../results/DirectedPolymer.predictiveEndpointProbability.md) · definition · `DirectedPolymer.predictiveEndpointProbability` · [map](DirectedPolymer.predictiveEndpointProbability.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 3.12 · Space and time shifts of the environment](../results/DirectedPolymer.environmentShift.md) · definition · `DirectedPolymer.environmentShift` · [map](DirectedPolymer.environmentShift.md)
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum` · [map](DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)
- [Definition 1.13 · Polymer measure on paths](../results/DirectedPolymer.polymerMeasure.md) · definition · `DirectedPolymer.polymerMeasure` · [map](DirectedPolymer.polymerMeasure.md)
- [Theorem 3.16 · Translation of normalized partition functions](../results/DirectedPolymer.normalizedPartitionFunctions_environmentShift.md) · theorem · `DirectedPolymer.normalizedPartitionFunctions_environmentShift` · [map](DirectedPolymer.normalizedPartitionFunctions_environmentShift.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)
- [Definition 5.11 · Polymer visit probability](../results/DirectedPolymer.polymerVisitProbability.md) · definition · `DirectedPolymer.polymerVisitProbability` · [map](DirectedPolymer.polymerVisitProbability.md)

### Additional ingredients in the proof

- [Theorem 1.63 · Real-valued martingale version of the normalized partition function](../results/DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction.md) · theorem · `DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction.md)
- [Theorem 5.26 · Deterministic limit of the logarithm of Wₙ per step](../results/DirectedPolymer.exists_unique_normalized_free_energy_ae_L1_limit.md) · theorem · `DirectedPolymer.exists_unique_normalized_free_energy_ae_L1_limit` · [map](DirectedPolymer.exists_unique_normalized_free_energy_ae_L1_limit.md)
- [Theorem 3.22 · Almost sure convergence of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit.md)
- [Theorem 1.19 · Point-to-plane partition function at zero duration](../results/DirectedPolymer.pointToPlanePartitionFunction_zero_duration.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_zero_duration` · [map](DirectedPolymer.pointToPlanePartitionFunction_zero_duration.md)
- [Theorem 5.16 · Bounds on conditional and expected interval overlap](../results/DirectedPolymer.conditionalOverlap_and_expectedIntervalOverlap_bounds.md) · theorem · `DirectedPolymer.conditionalOverlap_and_expectedIntervalOverlap_bounds` · [map](DirectedPolymer.conditionalOverlap_and_expectedIntervalOverlap_bounds.md)
- [Theorem 5.30 · Almost sure and mean convergence to normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_ae_L1_limit.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_ae_L1_limit` · [map](DirectedPolymer.normalizedFreeEnergy_ae_L1_limit.md)
- [Theorem 1.21 · Concatenation with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction_concatenation.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_concatenation` · [map](DirectedPolymer.pointToPlanePartitionFunction_concatenation.md)
- [Theorem 1.60 · Mean normalized point-to-plane partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md)
- [Definition 1.57 · Disorder filtration](../results/DirectedPolymer.disorderFiltration.md) · definition · `DirectedPolymer.disorderFiltration` · [map](DirectedPolymer.disorderFiltration.md)
- [Theorem 5.28 · Limit, supremum and bounds for normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_characterization.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_characterization` · [map](DirectedPolymer.normalizedFreeEnergy_characterization.md)
- [Theorem 4.32 · Lower bound on minus the expected logarithm of a weighted mean](../results/DirectedPolymer.weightedMean_neg_log_expectation_ge.md) · theorem · `DirectedPolymer.weightedMean_neg_log_expectation_ge` · [map](DirectedPolymer.weightedMean_neg_log_expectation_ge.md)
- [Definition 3.21 · Lower limit of the normalized partition functions](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit.md)
- [Theorem 7.3 · Negative normalized free energy implies strong disorder](../results/DirectedPolymer.strongDisorder_of_normalizedFreeEnergy_neg.md) · theorem · `DirectedPolymer.strongDisorder_of_normalizedFreeEnergy_neg` · [map](DirectedPolymer.strongDisorder_of_normalizedFreeEnergy_neg.md)
- [Theorem 5.14 · Normalization of visit probabilities](../results/DirectedPolymer.polymerVisitProbability_normalization_and_bounds.md) · theorem · `DirectedPolymer.polymerVisitProbability_normalization_and_bounds` · [map](DirectedPolymer.polymerVisitProbability_normalization_and_bounds.md)
- [Theorem 4.30 · Partition function ratio after adding one layer](../results/DirectedPolymer.normalizedPointToPlane_ratio_eq_predictive_weighted_mean.md) · theorem · `DirectedPolymer.normalizedPointToPlane_ratio_eq_predictive_weighted_mean` · [map](DirectedPolymer.normalizedPointToPlane_ratio_eq_predictive_weighted_mean.md)
- [Definition 5.12 · Overlap with a fixed path](../results/DirectedPolymer.conditionalOverlap.md) · definition · `DirectedPolymer.conditionalOverlap` · [map](DirectedPolymer.conditionalOverlap.md)
- [Theorem 5.22 · Positivity and log integrability of the partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_pos_finite_and_integrable_log.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_pos_finite_and_integrable_log` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_pos_finite_and_integrable_log.md)
- [Definition 3.13 · Strong disorder](../results/DirectedPolymer.StrongDisorder.md) · definition · `DirectedPolymer.StrongDisorder` · [map](DirectedPolymer.StrongDisorder.md)
- [Theorem 1.62 · Martingale property of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property.md)
- [Theorem 1.58 · Mean of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_mean_one.md) · theorem · `DirectedPolymer.normalizedDisorderWeight_mean_one` · [map](DirectedPolymer.normalizedDisorderWeight_mean_one.md)
- [Theorem 4.29 · Normalization of the predictive endpoint distribution](../results/DirectedPolymer.predictiveEndpointProbability_normalization_and_overlap_bounds.md) · theorem · `DirectedPolymer.predictiveEndpointProbability_normalization_and_overlap_bounds` · [map](DirectedPolymer.predictiveEndpointProbability_normalization_and_overlap_bounds.md)
- [Theorem 3.19 · Zero-one law for weak disorder](../results/DirectedPolymer.disorder_zero_one_law.md) · theorem · `DirectedPolymer.disorder_zero_one_law` · [map](DirectedPolymer.disorder_zero_one_law.md)
- [Definition 1.56 · Transition probability of the reference walk](../results/DirectedPolymer.referenceWalkTransitionProbability.md) · definition · `DirectedPolymer.referenceWalkTransitionProbability` · [map](DirectedPolymer.referenceWalkTransitionProbability.md)
- [Theorem 4.31 · Bounds on the first two moments of minus the logarithm of a weighted mean](../results/DirectedPolymer.weightedMean_log_expectation_and_second_moment_le.md) · theorem · `DirectedPolymer.weightedMean_log_expectation_and_second_moment_le` · [map](DirectedPolymer.weightedMean_log_expectation_and_second_moment_le.md)
- [Theorem 5.15 · Visit probability from two partition functions](../results/DirectedPolymer.polymerVisitProbability_eq_partition_function_ratio.md) · theorem · `DirectedPolymer.polymerVisitProbability_eq_partition_function_ratio` · [map](DirectedPolymer.polymerVisitProbability_eq_partition_function_ratio.md)
- [Definition 3.1 · Weak disorder](../results/DirectedPolymer.WeakDisorder.md) · definition · `DirectedPolymer.WeakDisorder` · [map](DirectedPolymer.WeakDisorder.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 6.6 · Cumulative predictive overlap and the negative logarithm of Wₙ](../results/DirectedPolymer.neg_log_normalizedPointToPlane_eventually_comparable_to_predictiveEndpointOverlap.md) · theorem · `DirectedPolymer.neg_log_normalizedPointToPlane_eventually_comparable_to_predictiveEndpointOverlap` · [map](DirectedPolymer.neg_log_normalizedPointToPlane_eventually_comparable_to_predictiveEndpointOverlap.md)
- [Theorem 6.1 · Predictive and endpoint overlap at successive times](../results/DirectedPolymer.predictiveEndpointOverlap_comparison_with_endpointOverlap.md) · theorem · `DirectedPolymer.predictiveEndpointOverlap_comparison_with_endpointOverlap` · [map](DirectedPolymer.predictiveEndpointOverlap_comparison_with_endpointOverlap.md)
- [Theorem 6.4 · Almost sure summability of endpoint and predictive overlaps on the event W∞ > 0](../results/DirectedPolymer.summable_endpointOverlap_of_positive_partitionFunction_limit_ae.md) · theorem · `DirectedPolymer.summable_endpointOverlap_of_positive_partitionFunction_limit_ae` · [map](DirectedPolymer.summable_endpointOverlap_of_positive_partitionFunction_limit_ae.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
