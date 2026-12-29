# Theorem 12.6 · Characterization of the first crossing time — dependency map

[Interactive map](DirectedPolymer.firstCrossingTime_and_valueAtFirstCrossing.html) · [Dependency data](DirectedPolymer.firstCrossingTime_and_valueAtFirstCrossing.json) · [Theorem 12.6 · Characterization of the first crossing time](../results/DirectedPolymer.firstCrossingTime_and_valueAtFirstCrossing.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.FirstCrossings.A1
#check DirectedPolymer.firstCrossingTime_and_valueAtFirstCrossing
```

One import loads the prerequisites. Use the discrete process and level in the declaration.

A finite time is the first crossing exactly when it is positive, the threshold is reached there and every earlier positive time is below it. On this event the crossing value equals the process at that time.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“First crossing and the value reached” uses “Value at the first crossing”.

“Value at the first crossing” uses “First positive crossing time”.

## All indexed dependencies (2)

### Named in the type

- [Definition 12.4 · First crossing time after time zero](../results/DirectedPolymer.firstCrossingTime.md) · definition · `DirectedPolymer.firstCrossingTime` · [map](DirectedPolymer.firstCrossingTime.md)
- [Definition 12.5 · Value at the first crossing](../results/DirectedPolymer.valueAtFirstCrossing.md) · definition · `DirectedPolymer.valueAtFirstCrossing` · [map](DirectedPolymer.valueAtFirstCrossing.md)

## Used by (11)

### Crossings and moments in weak disorder

- [Theorem 12.3 · First downward crossing criterion for a fixed negative moment](../results/DirectedPolymer.uniform_negative_moment_bound_iff_first_downcrossing_moment.md) · theorem · `DirectedPolymer.uniform_negative_moment_bound_iff_first_downcrossing_moment` · [map](DirectedPolymer.uniform_negative_moment_bound_iff_first_downcrossing_moment.md)
- [Theorem 12.14 · Positive moments of the supremum of |log Wₙ|](../results/DirectedPolymer.normalizedPointToPlane_log_maximal_moment_lt_top.md) · theorem · `DirectedPolymer.normalizedPointToPlane_log_maximal_moment_lt_top` · [map](DirectedPolymer.normalizedPointToPlane_log_maximal_moment_lt_top.md)
- [Theorem 12.15 · Almost sure and Lᵖ convergence of log Wₙ for every p > 0](../results/DirectedPolymer.normalizedPointToPlane_log_tendsto_Lp.md) · theorem · `DirectedPolymer.normalizedPointToPlane_log_tendsto_Lp` · [map](DirectedPolymer.normalizedPointToPlane_log_tendsto_Lp.md)
- [Theorem 12.8 · Decomposition of the mean at the first crossing](../results/DirectedPolymer.normalizedPointToPlane_first_crossing_decomposition.md) · theorem · `DirectedPolymer.normalizedPointToPlane_first_crossing_decomposition` · [map](DirectedPolymer.normalizedPointToPlane_first_crossing_decomposition.md)
- [Theorem 12.10 · Disorder phases from the mean at the first crossing](../results/DirectedPolymer.disorderPhases_iff_first_crossing_mean.md) · theorem · `DirectedPolymer.disorderPhases_iff_first_crossing_mean` · [map](DirectedPolymer.disorderPhases_iff_first_crossing_mean.md)
- [Theorem 12.9 · Limiting mean identity and crossing probability bound](../results/DirectedPolymer.normalizedPointToPlane_first_crossing_identity_and_probability_le.md) · theorem · `DirectedPolymer.normalizedPointToPlane_first_crossing_identity_and_probability_le` · [map](DirectedPolymer.normalizedPointToPlane_first_crossing_identity_and_probability_le.md)
- [Theorem 12.2 · Weak disorder criterion via a uniform negative moment bound](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.md) · theorem · `DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound` · [map](DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.md)

### Spatial covariance and meetings of two paths

- [Theorem 13.24 · Logarithmic bound on the conditional mean meeting count over all durations](../results/DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le.md) · theorem · `DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le` · [map](DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le.md)
- [Theorem 13.28 · Convergence in Lʳ of the conditional mean meeting count for every r > 0](../results/DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one.md) · theorem · `DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one` · [map](DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one.md)
- [Theorem 13.27 · Exponential tail of the maximal conditional mean meeting count](../results/DirectedPolymer.measure_iSup_expected_collision_count_ge_le.md) · theorem · `DirectedPolymer.measure_iSup_expected_collision_count_ge_le` · [map](DirectedPolymer.measure_iSup_expected_collision_count_ge_le.md)
- [Theorem 13.23 · Uniform exponential moments of the meeting count and its conditional mean](../results/DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap.md) · theorem · `DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap` · [map](DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap.md)

## Common internal steps outside the counts

- [Theorem 12.1 · Weak disorder criterion via a uniform moment bound of order 1 < p < 2](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md) · theorem · `DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound` · [map](DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
