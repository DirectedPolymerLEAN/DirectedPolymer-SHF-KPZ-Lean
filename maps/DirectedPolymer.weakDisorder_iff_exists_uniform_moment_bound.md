# Theorem 12.1 · Weak disorder criterion via a uniform moment bound of order 1 < p < 2 — dependency map

[Interactive map](DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.html) · [Dependency data](DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.json) · [Theorem 12.1 · Weak disorder criterion via a uniform moment bound of order 1 < p < 2](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.StoppedMoments.C3
#check DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound
```

One import loads the prerequisites. Assume a finite exponential moment at 2β and independent disorder of the given law. This also gives the normalization at β.

Fix the walk law and starting site. Use independent disorder variables with a common law. With a finite exponential moment at 2β, weak disorder is equivalent to a uniform moment bound at some order strictly between one and two.

See the full entry for notation, qualifications and all hypotheses.



After all arguments are supplied, h.mp takes weak disorder to the existence of a uniform moment of order strictly between one and two. The converse uses h.mpr.

### Compare statements and assumptions

- [Theorem 12.2 · Weak disorder criterion via a uniform negative moment bound](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.md)



## Diagram in words

The implication from a uniform moment to weak disorder uses uniform integrability. In the other direction the first crossing and control of the maximum matter.

“Weak disorder criterion via a uniform moment bound of order 1 < p < 2” uses “Weak disorder and integrability of the all-time supremum of Wₙ”.

“Weak disorder criterion via a uniform moment bound of order 1 < p < 2” uses “Value at the first crossing”.

“Weak disorder criterion via a uniform moment bound of order 1 < p < 2” uses “Weak disorder from a uniform moment bound of order greater than one”.

“Weak disorder and integrability of the all-time supremum of Wₙ” uses “The zero-one law for the phase”.

“Weak disorder from a uniform moment bound of order greater than one” uses “Uniform integrability and the disorder phase”.

## All indexed dependencies (51)

### Named in the type

- [Definition 1.3 · Normalized partition function with a free endpoint](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 3.1 · Weak disorder](../results/DirectedPolymer.WeakDisorder.md) · definition · `DirectedPolymer.WeakDisorder` · [map](DirectedPolymer.WeakDisorder.md)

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

- [Theorem 11.14 · Conditional expectation of a convex function of the partition function ratio](../results/DirectedPolymer.condExp_convex_ratio_le.md) · theorem · `DirectedPolymer.condExp_convex_ratio_le` · [map](DirectedPolymer.condExp_convex_ratio_le.md)
- [Theorem 10.12 · Weak disorder from a uniform moment bound of order greater than one](../results/DirectedPolymer.weakDisorder_of_uniform_rpow_moment_bound.md) · theorem · `DirectedPolymer.weakDisorder_of_uniform_rpow_moment_bound` · [map](DirectedPolymer.weakDisorder_of_uniform_rpow_moment_bound.md)
- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)
- [Theorem 1.63 · Real-valued martingale version of the normalized partition function](../results/DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction.md) · theorem · `DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction.md)
- [Theorem 3.22 · Almost sure convergence of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit.md)
- [Theorem 1.19 · Point-to-plane partition function at zero duration](../results/DirectedPolymer.pointToPlanePartitionFunction_zero_duration.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_zero_duration` · [map](DirectedPolymer.pointToPlanePartitionFunction_zero_duration.md)
- [Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · definition · `DirectedPolymer.annealedFreeEnergy` · [map](DirectedPolymer.annealedFreeEnergy.md)
- [Theorem 3.25 · Maximal and fractional moments in strong disorder](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_strong_disorder_consequences.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_strong_disorder_consequences` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_strong_disorder_consequences.md)
- [Theorem 1.21 · Concatenation with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction_concatenation.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_concatenation` · [map](DirectedPolymer.pointToPlanePartitionFunction_concatenation.md)
- [Theorem 1.60 · Mean normalized point-to-plane partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md)
- [Definition 12.4 · First crossing time after time zero](../results/DirectedPolymer.firstCrossingTime.md) · definition · `DirectedPolymer.firstCrossingTime` · [map](DirectedPolymer.firstCrossingTime.md)
- [Definition 1.57 · Disorder filtration](../results/DirectedPolymer.disorderFiltration.md) · definition · `DirectedPolymer.disorderFiltration` · [map](DirectedPolymer.disorderFiltration.md)
- [Definition 11.10 · Law of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw.md)
- [Definition 3.21 · Lower limit of the normalized partition functions](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit.md)
- [Theorem 5.14 · Normalization of visit probabilities](../results/DirectedPolymer.polymerVisitProbability_normalization_and_bounds.md) · theorem · `DirectedPolymer.polymerVisitProbability_normalization_and_bounds` · [map](DirectedPolymer.polymerVisitProbability_normalization_and_bounds.md)
- [Definition 1.54 · Field of normalized site weights](../results/DirectedPolymer.normalizedGibbsFactor.md) · definition · `DirectedPolymer.normalizedGibbsFactor` · [map](DirectedPolymer.normalizedGibbsFactor.md)
- [Theorem 4.30 · Partition function ratio after adding one layer](../results/DirectedPolymer.normalizedPointToPlane_ratio_eq_predictive_weighted_mean.md) · theorem · `DirectedPolymer.normalizedPointToPlane_ratio_eq_predictive_weighted_mean` · [map](DirectedPolymer.normalizedPointToPlane_ratio_eq_predictive_weighted_mean.md)
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Theorem 1.12 · Positivity of the point-to-plane partition function](../results/DirectedPolymer.pointToPlanePartitionFunction_pos.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_pos` · [map](DirectedPolymer.pointToPlanePartitionFunction_pos.md)
- [Definition 4.27 · Predictive endpoint distribution](../results/DirectedPolymer.predictiveEndpointProbability.md) · definition · `DirectedPolymer.predictiveEndpointProbability` · [map](DirectedPolymer.predictiveEndpointProbability.md)
- [Definition 4.28 · Predictive endpoint overlap](../results/DirectedPolymer.predictiveEndpointOverlap.md) · definition · `DirectedPolymer.predictiveEndpointOverlap` · [map](DirectedPolymer.predictiveEndpointOverlap.md)
- [Theorem 3.18 · Disorder phases from the lower limit of the normalized partition function](../results/DirectedPolymer.disorderPhases_iff_lowerLimit.md) · theorem · `DirectedPolymer.disorderPhases_iff_lowerLimit` · [map](DirectedPolymer.disorderPhases_iff_lowerLimit.md)
- [Theorem 11.11 · Independence of the partition function law from the starting point](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw_eq_map_and_mean.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw_eq_map_and_mean` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw_eq_map_and_mean.md)
- [Definition 3.12 · Space and time shifts of the environment](../results/DirectedPolymer.environmentShift.md) · definition · `DirectedPolymer.environmentShift` · [map](DirectedPolymer.environmentShift.md)
- [Definition 3.13 · Strong disorder](../results/DirectedPolymer.StrongDisorder.md) · definition · `DirectedPolymer.StrongDisorder` · [map](DirectedPolymer.StrongDisorder.md)
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum` · [map](DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)
- [Theorem 1.62 · Martingale property of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property.md)
- [Theorem 1.58 · Mean of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_mean_one.md) · theorem · `DirectedPolymer.normalizedDisorderWeight_mean_one` · [map](DirectedPolymer.normalizedDisorderWeight_mean_one.md)
- [Definition 1.13 · Polymer measure on paths](../results/DirectedPolymer.polymerMeasure.md) · definition · `DirectedPolymer.polymerMeasure` · [map](DirectedPolymer.polymerMeasure.md)
- [Theorem 4.29 · Normalization of the predictive endpoint distribution](../results/DirectedPolymer.predictiveEndpointProbability_normalization_and_overlap_bounds.md) · theorem · `DirectedPolymer.predictiveEndpointProbability_normalization_and_overlap_bounds` · [map](DirectedPolymer.predictiveEndpointProbability_normalization_and_overlap_bounds.md)
- [Theorem 3.19 · Zero-one law for weak disorder](../results/DirectedPolymer.disorder_zero_one_law.md) · theorem · `DirectedPolymer.disorder_zero_one_law` · [map](DirectedPolymer.disorder_zero_one_law.md)
- [Definition 1.56 · Transition probability of the reference walk](../results/DirectedPolymer.referenceWalkTransitionProbability.md) · definition · `DirectedPolymer.referenceWalkTransitionProbability` · [map](DirectedPolymer.referenceWalkTransitionProbability.md)
- [Theorem 3.16 · Translation of normalized partition functions](../results/DirectedPolymer.normalizedPartitionFunctions_environmentShift.md) · theorem · `DirectedPolymer.normalizedPartitionFunctions_environmentShift` · [map](DirectedPolymer.normalizedPartitionFunctions_environmentShift.md)
- [Theorem 3.2 · Uniform integrability criterion for weak disorder](../results/DirectedPolymer.disorderPhases_iff_uniformIntegrable.md) · theorem · `DirectedPolymer.disorderPhases_iff_uniformIntegrable` · [map](DirectedPolymer.disorderPhases_iff_uniformIntegrable.md)
- [Definition 12.5 · Value at the first crossing](../results/DirectedPolymer.valueAtFirstCrossing.md) · definition · `DirectedPolymer.valueAtFirstCrossing` · [map](DirectedPolymer.valueAtFirstCrossing.md)
- [Definition 4.7 · Variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeightVariance.md) · definition · `DirectedPolymer.normalizedDisorderWeightVariance` · [map](DirectedPolymer.normalizedDisorderWeightVariance.md)
- [Theorem 5.15 · Visit probability from two partition functions](../results/DirectedPolymer.polymerVisitProbability_eq_partition_function_ratio.md) · theorem · `DirectedPolymer.polymerVisitProbability_eq_partition_function_ratio` · [map](DirectedPolymer.polymerVisitProbability_eq_partition_function_ratio.md)
- [Definition 5.11 · Polymer visit probability](../results/DirectedPolymer.polymerVisitProbability.md) · definition · `DirectedPolymer.polymerVisitProbability` · [map](DirectedPolymer.polymerVisitProbability.md)
- [Theorem 11.16 · Weak disorder and integrability of the all-time supremum of Wₙ](../results/DirectedPolymer.weakDisorder_iff_lintegral_iSup_lt_top.md) · theorem · `DirectedPolymer.weakDisorder_iff_lintegral_iSup_lt_top` · [map](DirectedPolymer.weakDisorder_iff_lintegral_iSup_lt_top.md)
- [Theorem 4.9 · Finiteness of the variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance.md) · theorem · `DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance` · [map](DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 12.6 · Characterization of the first crossing time](../results/DirectedPolymer.firstCrossingTime_and_valueAtFirstCrossing.md) · theorem · `DirectedPolymer.firstCrossingTime_and_valueAtFirstCrossing` · [map](DirectedPolymer.firstCrossingTime_and_valueAtFirstCrossing.md)
- [Theorem 12.7 · The first crossing is a stopping time](../results/DirectedPolymer.isStoppingTime_firstCrossingTime_normalizedPointToPlane.md) · theorem · `DirectedPolymer.isStoppingTime_firstCrossingTime_normalizedPointToPlane` · [map](DirectedPolymer.isStoppingTime_firstCrossingTime_normalizedPointToPlane.md)
- [Theorem 12.11 · Finite-time moment bound from a single site](../results/DirectedPolymer.normalizedPointToPlane_moment_le_single_site_moment_pow.md) · theorem · `DirectedPolymer.normalizedPointToPlane_moment_le_single_site_moment_pow` · [map](DirectedPolymer.normalizedPointToPlane_moment_le_single_site_moment_pow.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
