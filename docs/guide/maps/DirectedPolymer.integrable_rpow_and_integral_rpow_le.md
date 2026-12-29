# Theorem 7.9 · Jensen’s inequality for fractional moments — dependency map

[Interactive map](DirectedPolymer.integrable_rpow_and_integral_rpow_le.html) · [Dependency data](DirectedPolymer.integrable_rpow_and_integral_rpow_le.json) · [Theorem 7.9 · Jensen’s inequality for fractional moments](../results/DirectedPolymer.integrable_rpow_and_integral_rpow_le.md)

## Using the theorem

```lean
import DirectedPolymer.FractionalMoments
#check DirectedPolymer.integrable_rpow_and_integral_rpow_le
```

One import loads the prerequisites. The power inequalities allow exponent one. The change-of-measure estimate needs an exponent strictly between zero and one.

For an integrable nonnegative random variable and 0 < γ ≤ 1, the mean of its γ-th power is at most the γ-th power of its mean.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“A uniform moment bound of some order above one up to the L² boundary for simple symmetric walk” uses “A fractional moment from the first moment”.

“From a negative moment to exponential collision bounds” uses “A fractional moment from the first moment”.

“From a logarithmic moment to a mean overlap bound” uses “A fractional moment from the first moment”.

## All indexed dependencies (0)

No earlier indexed library dependency.

## Used by (14)

### Collision and entropy criteria

- [Theorem 10.14 · Necessary condition for strong disorder of simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_one_lt_variance_mul_green_of_strongDisorder.md) · theorem · `DirectedPolymer.simpleSymmetric_one_lt_variance_mul_green_of_strongDisorder` · [map](DirectedPolymer.simpleSymmetric_one_lt_variance_mul_green_of_strongDisorder.md)
- [Theorem 10.13 · A uniform moment bound of some order above one up to the L² boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_uniform_partition_moment_of_variance_mul_green_le_one.md) · theorem · `DirectedPolymer.simpleSymmetric_uniform_partition_moment_of_variance_mul_green_le_one` · [map](DirectedPolymer.simpleSymmetric_uniform_partition_moment_of_variance_mul_green_le_one.md)
- [Theorem 10.3 · Weak disorder up to the second-moment boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.md) · theorem · `DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one` · [map](DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.md)

### Spatial covariance and meetings of two paths

- [Theorem 13.24 · Logarithmic bound on the conditional mean meeting count over all durations](../results/DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le.md) · theorem · `DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le` · [map](DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le.md)
- [Theorem 13.28 · Convergence in Lʳ of the conditional mean meeting count for every r > 0](../results/DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one.md) · theorem · `DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one` · [map](DirectedPolymer.tendsto_expected_collision_count_Lp_of_variance_mul_green_lt_one.md)
- [Theorem 13.22 · Explicit two-sided bounds on mean full-path overlap](../results/DirectedPolymer.expected_full_path_overlap_two_sided_of_variance_mul_green_lt_one.md) · theorem · `DirectedPolymer.expected_full_path_overlap_two_sided_of_variance_mul_green_lt_one` · [map](DirectedPolymer.expected_full_path_overlap_two_sided_of_variance_mul_green_lt_one.md)
- [Theorem 13.20 · Exponential collision and overlap bounds for Gaussian disorder](../results/DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian.md) · theorem · `DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian` · [map](DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian.md)
- [Theorem 13.27 · Exponential tail of the maximal conditional mean meeting count](../results/DirectedPolymer.measure_iSup_expected_collision_count_ge_le.md) · theorem · `DirectedPolymer.measure_iSup_expected_collision_count_ge_le` · [map](DirectedPolymer.measure_iSup_expected_collision_count_ge_le.md)
- [Theorem 13.18 · Mean overlap bound from a logarithmic moment](../results/DirectedPolymer.expected_full_path_overlap_le_of_log_moment.md) · theorem · `DirectedPolymer.expected_full_path_overlap_le_of_log_moment` · [map](DirectedPolymer.expected_full_path_overlap_le_of_log_moment.md)
- [Theorem 13.17 · Exponential collision bound from a negative moment](../results/DirectedPolymer.polymer_collision_exponential_moment_le_of_inverse_moment.md) · theorem · `DirectedPolymer.polymer_collision_exponential_moment_le_of_inverse_moment` · [map](DirectedPolymer.polymer_collision_exponential_moment_le_of_inverse_moment.md)
- [Theorem 13.3 · Expected full-path overlap of order 1/N for a polymer of length N](../results/DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds.md) · theorem · `DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds` · [map](DirectedPolymer.exists_two_sided_expected_full_path_overlap_bounds.md)
- [Theorem 13.23 · Uniform exponential moments of the meeting count and its conditional mean](../results/DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap.md) · theorem · `DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap` · [map](DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap.md)

### Changes of measure and negative free energy

- [Theorem 19.32 · Weak disorder at the critical inverse temperature for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature.md) · theorem · `DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature` · [map](DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature.md)
- [Theorem 19.3 · Strong and very strong disorder for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md) · theorem · `DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg` · [map](DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
