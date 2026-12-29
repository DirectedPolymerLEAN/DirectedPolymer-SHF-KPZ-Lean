# Theorem 4.9 · Finiteness of the variance of a normalized site weight — dependency map

[Interactive map](DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance.html) · [Dependency data](DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance.json) · [Theorem 4.9 · Finiteness of the variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance.md)

## Using the theorem

```lean
import DirectedPolymer.CollisionSecondMoments
#check DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance
```

One import loads the prerequisites. Use the single-site law and exponential moment at β stated in the setting.

E[Y²] = 1 + σ(β)². This is finite exactly when E[exp(2βω)] is finite. In that case σ(β)² = exp(λ(2β) − 2λ(β)) − 1.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“When is the variance finite?” uses “Variance of a normalized weight”.

“When is the variance finite?” uses “Annealed free energy”.

“Variance of a normalized weight” uses “A normalized site weight”.

## All indexed dependencies (3)

### Named in the type

- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)
- [Definition 4.7 · Variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeightVariance.md) · definition · `DirectedPolymer.normalizedDisorderWeightVariance` · [map](DirectedPolymer.normalizedDisorderWeightVariance.md)

### Additional ingredients in the proof

- [Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · definition · `DirectedPolymer.annealedFreeEnergy` · [map](DirectedPolymer.annealedFreeEnergy.md)

## Used by (16)

### Paths and partition functions

- [Theorem 1.51 · Second-moment criterion via exponential moments](../results/DirectedPolymer.normalizedPointToPlane_second_moment_iff_exp_mul_meeting_probability.md) · theorem · `DirectedPolymer.normalizedPointToPlane_second_moment_iff_exp_mul_meeting_probability` · [map](DirectedPolymer.normalizedPointToPlane_second_moment_iff_exp_mul_meeting_probability.md)

### Second moments and convergence

- [Theorem 4.3 · Uniform second-moment bounds at small inverse temperature](../results/DirectedPolymer.normalizedPointToPlane_uniform_small_beta_and_weakDisorder.md) · theorem · `DirectedPolymer.normalizedPointToPlane_uniform_small_beta_and_weakDisorder` · [map](DirectedPolymer.normalizedPointToPlane_uniform_small_beta_and_weakDisorder.md)

### Free energy and critical points

- [Theorem 5.40 · Monotonicity of the variance of a normalized weight](../results/DirectedPolymer.normalizedDisorderWeightVariance_mono_and_strictMono_of_finite.md) · theorem · `DirectedPolymer.normalizedDisorderWeightVariance_mono_and_strictMono_of_finite` · [map](DirectedPolymer.normalizedDisorderWeightVariance_mono_and_strictMono_of_finite.md)
- [Theorem 5.44 · The second-moment threshold is at most the weak-disorder threshold](../results/DirectedPolymer.l2CriticalInverseTemperature_le_criticalInverseTemperature.md) · theorem · `DirectedPolymer.l2CriticalInverseTemperature_le_criticalInverseTemperature` · [map](DirectedPolymer.l2CriticalInverseTemperature_le_criticalInverseTemperature.md)
- [Theorem 5.46 · Positive thresholds in affine dimension at least three](../results/DirectedPolymer.criticalInverseTemperatures_pos_of_three_le_supportAffineDimension.md) · theorem · `DirectedPolymer.criticalInverseTemperatures_pos_of_three_le_supportAffineDimension` · [map](DirectedPolymer.criticalInverseTemperatures_pos_of_three_le_supportAffineDimension.md)
- [Theorem 5.41 · Strict collision bound below the second-moment threshold](../results/DirectedPolymer.variance_mul_collisionGreenFunction_lt_one_of_lt_l2CriticalInverseTemperature.md) · theorem · `DirectedPolymer.variance_mul_collisionGreenFunction_lt_one_of_lt_l2CriticalInverseTemperature` · [map](DirectedPolymer.variance_mul_collisionGreenFunction_lt_one_of_lt_l2CriticalInverseTemperature.md)
- [Theorem 5.43 · Second-moment threshold via uniform moment bounds](../results/DirectedPolymer.l2CriticalInverseTemperature_eq_sSup_of_bounded_second_moments.md) · theorem · `DirectedPolymer.l2CriticalInverseTemperature_eq_sSup_of_bounded_second_moments` · [map](DirectedPolymer.l2CriticalInverseTemperature_eq_sSup_of_bounded_second_moments.md)
- [Theorem 5.3 · Collision bound at the second-moment threshold](../results/DirectedPolymer.l2CriticalInverseTemperature_endpoint.md) · theorem · `DirectedPolymer.l2CriticalInverseTemperature_endpoint` · [map](DirectedPolymer.l2CriticalInverseTemperature_endpoint.md)
- [Theorem 5.45 · Positivity criterion for the second-moment threshold](../results/DirectedPolymer.l2CriticalInverseTemperature_pos_iff.md) · theorem · `DirectedPolymer.l2CriticalInverseTemperature_pos_iff` · [map](DirectedPolymer.l2CriticalInverseTemperature_pos_iff.md)

### Collision and entropy criteria

- [Theorem 10.7 · Collision criterion for vanishing critical inverse temperatures](../results/DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top.md) · theorem · `DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top` · [map](DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top.md)
- [Theorem 10.6 · Simultaneous vanishing of the two critical inverse temperatures](../results/DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero.md) · theorem · `DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero` · [map](DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero.md)

### Crossings and moments in weak disorder

- [Theorem 12.1 · Weak disorder criterion via a uniform moment bound of order 1 < p < 2](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md) · theorem · `DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound` · [map](DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md)

### Spatial covariance and meetings of two paths

- [Theorem 13.20 · Exponential collision and overlap bounds for Gaussian disorder](../results/DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian.md) · theorem · `DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian` · [map](DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian.md)

### Site weights, Gaussian disorder and concentration

- [Theorem 15.13 · Moment bounds for partition functions averaged over starting sites in Gaussian disorder](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian.md)
- [Theorem 15.6 · Site weight variance as inverse temperature tends to zero](../results/DirectedPolymer.normalizedDisorderWeightVariance_tendsto_div_sq.md) · theorem · `DirectedPolymer.normalizedDisorderWeightVariance_tendsto_div_sq` · [map](DirectedPolymer.normalizedDisorderWeightVariance_tendsto_div_sq.md)

### Changes of measure and negative free energy

- [Theorem 19.2 · For β ≥ 0, normalized free energy is negative exactly above the weak-disorder threshold](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt` · [map](DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
