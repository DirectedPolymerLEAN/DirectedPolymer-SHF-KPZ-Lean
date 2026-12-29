# Theorem 7.8 · Hölder’s inequality with a change of measure — dependency map

[Interactive map](DirectedPolymer.integrable_rpow_and_integral_rpow_le_change_of_measure.html) · [Dependency data](DirectedPolymer.integrable_rpow_and_integral_rpow_le_change_of_measure.json) · [Theorem 7.8 · Hölder’s inequality with a change of measure](../results/DirectedPolymer.integrable_rpow_and_integral_rpow_le_change_of_measure.md)

## Using the theorem

```lean
import DirectedPolymer.FractionalMoments
#check DirectedPolymer.integrable_rpow_and_integral_rpow_le_change_of_measure
```

One import loads the prerequisites. The power inequalities allow exponent one. The change-of-measure estimate needs an exponent strictly between zero and one.

Let 0 < γ < 1. Suppose X is nonnegative and g is strictly positive almost everywhere. If the product gX and g^(−γ/(1−γ)) are integrable, then X^(γ) is integrable. Its integral is at most the product of the integral of gX raised to γ and the integral of g^(−γ/(1−γ)) raised to 1 − γ.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Bounding a fractional moment under the original law by a change of measure” uses “Hölder’s inequality with a change of measure”.

“Recurrent collisions imply strong disorder for nonconstant disorder and admissible β ≠ 0” uses “Hölder’s inequality with a change of measure”.

“From a negative moment to exponential collision bounds” uses “Hölder’s inequality with a change of measure”.

## All indexed dependencies (0)

No earlier indexed library dependency.

## Used by (8)

### Free energy and critical points

- [Theorem 5.10 · Bounding a fractional moment under the original law by a change of measure](../results/DirectedPolymer.integrable_rpow_and_integral_rpow_le_finite_environment_tilt.md) · theorem · `DirectedPolymer.integrable_rpow_and_integral_rpow_le_finite_environment_tilt` · [map](DirectedPolymer.integrable_rpow_and_integral_rpow_le_finite_environment_tilt.md)

### Collision and entropy criteria

- [Theorem 10.7 · Collision criterion for vanishing critical inverse temperatures](../results/DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top.md) · theorem · `DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top` · [map](DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top.md)
- [Theorem 10.1 · Recurrent collisions imply strong disorder for nonconstant disorder and admissible β ≠ 0](../results/DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top.md) · theorem · `DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top` · [map](DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top.md)
- [Theorem 10.6 · Simultaneous vanishing of the two critical inverse temperatures](../results/DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero.md) · theorem · `DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero` · [map](DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero.md)

### Spatial covariance and meetings of two paths

- [Theorem 13.24 · Logarithmic bound on the conditional mean meeting count over all durations](../results/DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le.md) · theorem · `DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le` · [map](DirectedPolymer.measure_exists_full_path_overlap_ge_log_add_le.md)
- [Theorem 13.20 · Exponential collision and overlap bounds for Gaussian disorder](../results/DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian.md) · theorem · `DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian` · [map](DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian.md)
- [Theorem 13.17 · Exponential collision bound from a negative moment](../results/DirectedPolymer.polymer_collision_exponential_moment_le_of_inverse_moment.md) · theorem · `DirectedPolymer.polymer_collision_exponential_moment_le_of_inverse_moment` · [map](DirectedPolymer.polymer_collision_exponential_moment_le_of_inverse_moment.md)
- [Theorem 13.23 · Uniform exponential moments of the meeting count and its conditional mean](../results/DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap.md) · theorem · `DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap` · [map](DirectedPolymer.uniform_exponential_moment_collisions_and_full_path_overlap.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
