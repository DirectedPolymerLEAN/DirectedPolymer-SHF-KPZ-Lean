# Theorem 12.3 · First downward crossing criterion for a fixed negative moment — dependency map

[Interactive map](DirectedPolymer.uniform_negative_moment_bound_iff_first_downcrossing_moment.html) · [Dependency data](DirectedPolymer.uniform_negative_moment_bound_iff_first_downcrossing_moment.json) · [Theorem 12.3 · First downward crossing criterion for a fixed negative moment](../results/DirectedPolymer.uniform_negative_moment_bound_iff_first_downcrossing_moment.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.NegativeMoments.A3
#check DirectedPolymer.uniform_negative_moment_bound_iff_first_downcrossing_moment
```

One import loads the prerequisites. Fix a positive real number r, the increment law, the disorder law and an admissible β. A separate negative moment assumption on one weight is unnecessary.

Fix r > 0. For A > 1 let H_A be the reciprocal of W at the first positive time when W ≤ 1/A, with value zero if there is no crossing. A uniform bound over all durations on the negative moment of order −r of the normalized partition function is equivalent to E[H_A^r] < 1 for some A. It is also equivalent to E[H_A^r] tending to zero as A increases to infinity.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“A fixed-order criterion using the first downward crossing” uses “First crossing and the value reached”.

“A fixed-order criterion using the first downward crossing” uses “Conditional expectation of a convex function of the partition function ratio”.

“A fixed-order criterion using the first downward crossing” shares an internal proof step with “Limit and supremum of negative moments”. The public counterpart is outside the dependency count.

“First crossing and the value reached” uses “Value at the first crossing”.

“Conditional expectation of a convex function of the partition function ratio” uses “Cutting a path with a free endpoint”.

The internal step shared with “Limit and supremum of negative moments” uses “Almost sure convergence to a finite limit”.

## All indexed dependencies (32)

### Named in the type

- [Definition 1.3 · Normalized partition function with a free endpoint](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 12.5 · Value at the first crossing](../results/DirectedPolymer.valueAtFirstCrossing.md) · definition · `DirectedPolymer.valueAtFirstCrossing` · [map](DirectedPolymer.valueAtFirstCrossing.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.14 · Gibbs weight at a single site](../results/DirectedPolymer.gibbsFactor.md) · definition · `DirectedPolymer.gibbsFactor` · [map](DirectedPolymer.gibbsFactor.md)
- [Definition 12.4 · First crossing time after time zero](../results/DirectedPolymer.firstCrossingTime.md) · definition · `DirectedPolymer.firstCrossingTime` · [map](DirectedPolymer.firstCrossingTime.md)
- [Definition 1.55 · Normalized partition function with a fixed endpoint](../results/DirectedPolymer.normalizedPointToPointPartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPointPartitionFunction` · [map](DirectedPolymer.normalizedPointToPointPartitionFunction.md)
- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

### Additional ingredients in the proof

- [Theorem 11.14 · Conditional expectation of a convex function of the partition function ratio](../results/DirectedPolymer.condExp_convex_ratio_le.md) · theorem · `DirectedPolymer.condExp_convex_ratio_le` · [map](DirectedPolymer.condExp_convex_ratio_le.md)
- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)
- [Theorem 1.63 · Real-valued martingale version of the normalized partition function](../results/DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction.md) · theorem · `DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction.md)
- [Theorem 3.22 · Almost sure convergence of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit.md)
- [Theorem 1.19 · Point-to-plane partition function at zero duration](../results/DirectedPolymer.pointToPlanePartitionFunction_zero_duration.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_zero_duration` · [map](DirectedPolymer.pointToPlanePartitionFunction_zero_duration.md)
- [Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · definition · `DirectedPolymer.annealedFreeEnergy` · [map](DirectedPolymer.annealedFreeEnergy.md)
- [Theorem 1.21 · Concatenation with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction_concatenation.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_concatenation` · [map](DirectedPolymer.pointToPlanePartitionFunction_concatenation.md)
- [Theorem 12.6 · Characterization of the first crossing time](../results/DirectedPolymer.firstCrossingTime_and_valueAtFirstCrossing.md) · theorem · `DirectedPolymer.firstCrossingTime_and_valueAtFirstCrossing` · [map](DirectedPolymer.firstCrossingTime_and_valueAtFirstCrossing.md)
- [Theorem 1.60 · Mean normalized point-to-plane partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md)
- [Definition 1.57 · Disorder filtration](../results/DirectedPolymer.disorderFiltration.md) · definition · `DirectedPolymer.disorderFiltration` · [map](DirectedPolymer.disorderFiltration.md)
- [Definition 11.10 · Law of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw.md)
- [Definition 3.21 · Lower limit of the normalized partition functions](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit.md)
- [Definition 1.54 · Field of normalized site weights](../results/DirectedPolymer.normalizedGibbsFactor.md) · definition · `DirectedPolymer.normalizedGibbsFactor` · [map](DirectedPolymer.normalizedGibbsFactor.md)
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Theorem 1.12 · Positivity of the point-to-plane partition function](../results/DirectedPolymer.pointToPlanePartitionFunction_pos.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_pos` · [map](DirectedPolymer.pointToPlanePartitionFunction_pos.md)
- [Theorem 11.11 · Independence of the partition function law from the starting point](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw_eq_map_and_mean.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw_eq_map_and_mean` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw_eq_map_and_mean.md)
- [Definition 3.12 · Space and time shifts of the environment](../results/DirectedPolymer.environmentShift.md) · definition · `DirectedPolymer.environmentShift` · [map](DirectedPolymer.environmentShift.md)
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum` · [map](DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)
- [Theorem 1.62 · Martingale property of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property.md)
- [Theorem 3.16 · Translation of normalized partition functions](../results/DirectedPolymer.normalizedPartitionFunctions_environmentShift.md) · theorem · `DirectedPolymer.normalizedPartitionFunctions_environmentShift` · [map](DirectedPolymer.normalizedPartitionFunctions_environmentShift.md)

## Used by (5)

### Crossings and moments in weak disorder

- [Theorem 12.2 · Weak disorder criterion via a uniform negative moment bound](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.md) · theorem · `DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound` · [map](DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.md)

### Spatial covariance and meetings of two paths

- [Theorem 13.24 · Logarithmic bound on the conditional mean meeting count over all durations](../results/DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le.md) · theorem · `DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le` · [map](DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le.md)
- [Theorem 13.28 · Convergence in Lʳ of the conditional mean meeting count for every r > 0](../results/DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one.md) · theorem · `DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one` · [map](DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one.md)
- [Theorem 13.27 · Exponential tail of the maximal conditional mean meeting count](../results/DirectedPolymer.measure_iSup_expected_collision_count_ge_le.md) · theorem · `DirectedPolymer.measure_iSup_expected_collision_count_ge_le` · [map](DirectedPolymer.measure_iSup_expected_collision_count_ge_le.md)
- [Theorem 13.23 · Uniform exponential moments of the meeting count and its conditional mean](../results/DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap.md) · theorem · `DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap` · [map](DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap.md)

## Common internal steps outside the counts

- [Theorem 12.12 · Monotone convergence of negative moments](../results/DirectedPolymer.normalizedPointToPlane_negative_moment_limit_and_supremum.md) · theorem · `DirectedPolymer.normalizedPointToPlane_negative_moment_limit_and_supremum` · [map](DirectedPolymer.normalizedPointToPlane_negative_moment_limit_and_supremum.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
