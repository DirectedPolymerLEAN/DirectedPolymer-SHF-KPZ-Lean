# Definition 12.4 · First crossing time after time zero — dependency map

[Interactive map](DirectedPolymer.firstCrossingTime.html) · [Dependency data](DirectedPolymer.firstCrossingTime.json) · [Definition 12.4 · First crossing time after time zero](../results/DirectedPolymer.firstCrossingTime.md)

## Using the definition

```lean
import DirectedPolymer.Frozen.StoppedMoments.B3
#check DirectedPolymer.firstCrossingTime
```

One import loads the prerequisites. Use the discrete process and level in the declaration.

Take the first strictly positive time at which the process reaches or exceeds the threshold. If there is no such time, the crossing time is infinite.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Value at the first crossing” uses “First positive crossing time”.

“The first crossing is a stopping time” uses “First positive crossing time”.

## All indexed dependencies (0)

No earlier indexed library dependency.

## Used by (15)

### Crossings and moments in weak disorder

- [Theorem 12.3 · First downward crossing criterion for a fixed negative moment](../results/DirectedPolymer.uniform_negative_moment_bound_iff_first_downcrossing_moment.md) · theorem · `DirectedPolymer.uniform_negative_moment_bound_iff_first_downcrossing_moment` · [map](DirectedPolymer.uniform_negative_moment_bound_iff_first_downcrossing_moment.md)
- [Theorem 12.14 · Positive moments of the supremum of |log Wₙ|](../results/DirectedPolymer.normalizedPointToPlane_log_maximal_moment_lt_top.md) · theorem · `DirectedPolymer.normalizedPointToPlane_log_maximal_moment_lt_top` · [map](DirectedPolymer.normalizedPointToPlane_log_maximal_moment_lt_top.md)
- [Theorem 12.15 · Almost sure and Lᵖ convergence of log Wₙ for every p > 0](../results/DirectedPolymer.normalizedPointToPlane_log_tendsto_Lp.md) · theorem · `DirectedPolymer.normalizedPointToPlane_log_tendsto_Lp` · [map](DirectedPolymer.normalizedPointToPlane_log_tendsto_Lp.md)
- [Theorem 12.8 · Decomposition of the mean at the first crossing](../results/DirectedPolymer.normalizedPointToPlane_first_crossing_decomposition.md) · theorem · `DirectedPolymer.normalizedPointToPlane_first_crossing_decomposition` · [map](DirectedPolymer.normalizedPointToPlane_first_crossing_decomposition.md)
- [Theorem 12.10 · Disorder phases from the mean at the first crossing](../results/DirectedPolymer.disorderPhases_iff_first_crossing_mean.md) · theorem · `DirectedPolymer.disorderPhases_iff_first_crossing_mean` · [map](DirectedPolymer.disorderPhases_iff_first_crossing_mean.md)
- [Theorem 12.6 · Characterization of the first crossing time](../results/DirectedPolymer.firstCrossingTime_and_valueAtFirstCrossing.md) · theorem · `DirectedPolymer.firstCrossingTime_and_valueAtFirstCrossing` · [map](DirectedPolymer.firstCrossingTime_and_valueAtFirstCrossing.md)
- [Theorem 12.7 · The first crossing is a stopping time](../results/DirectedPolymer.isStoppingTime_firstCrossingTime_normalizedPointToPlane.md) · theorem · `DirectedPolymer.isStoppingTime_firstCrossingTime_normalizedPointToPlane` · [map](DirectedPolymer.isStoppingTime_firstCrossingTime_normalizedPointToPlane.md)
- [Theorem 12.9 · Limiting mean identity and crossing probability bound](../results/DirectedPolymer.normalizedPointToPlane_first_crossing_identity_and_probability_le.md) · theorem · `DirectedPolymer.normalizedPointToPlane_first_crossing_identity_and_probability_le` · [map](DirectedPolymer.normalizedPointToPlane_first_crossing_identity_and_probability_le.md)
- [Definition 12.5 · Value at the first crossing](../results/DirectedPolymer.valueAtFirstCrossing.md) · definition · `DirectedPolymer.valueAtFirstCrossing` · [map](DirectedPolymer.valueAtFirstCrossing.md)
- [Theorem 12.2 · Weak disorder criterion via a uniform negative moment bound](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.md) · theorem · `DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound` · [map](DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.md)
- [Theorem 12.1 · Weak disorder criterion via a uniform moment bound of order 1 < p < 2](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md) · theorem · `DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound` · [map](DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md)

### Spatial covariance and meetings of two paths

- [Theorem 13.24 · Logarithmic bound on the conditional mean meeting count over all durations](../results/DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le.md) · theorem · `DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le` · [map](DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le.md)
- [Theorem 13.28 · Convergence in Lʳ of the conditional mean meeting count for every r > 0](../results/DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one.md) · theorem · `DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one` · [map](DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one.md)
- [Theorem 13.27 · Exponential tail of the maximal conditional mean meeting count](../results/DirectedPolymer.measure_iSup_expected_collision_count_ge_le.md) · theorem · `DirectedPolymer.measure_iSup_expected_collision_count_ge_le` · [map](DirectedPolymer.measure_iSup_expected_collision_count_ge_le.md)
- [Theorem 13.23 · Uniform exponential moments of the meeting count and its conditional mean](../results/DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap.md) · theorem · `DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap` · [map](DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
