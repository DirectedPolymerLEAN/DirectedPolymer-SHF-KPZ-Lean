# Definition 2.1 · Affine dimension of the step support — dependency map

[Interactive map](DirectedPolymer.stepDistributionSupportAffineDimension.html) · [Dependency data](DirectedPolymer.stepDistributionSupportAffineDimension.json) · [Definition 2.1 · Affine dimension of the step support](../results/DirectedPolymer.stepDistributionSupportAffineDimension.md)

## Using the definition

```lean
import DirectedPolymer.ReferenceWalk.Estimates
#check DirectedPolymer.stepDistributionSupportAffineDimension
```

One import loads the prerequisites. Take a probability law on integer increments. The affine dimension d′ is computed in the real vector space containing the support.

Measure the affine dimension of the increment support over the real numbers.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Affine dimension of the step support” uses “Sites in the integer lattice”.

## All indexed dependencies (1)

### Named in the type

- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

## Used by (23)

### Random walks and collisions

- [Theorem 2.13 · Affine dimension for simple symmetric walk](../results/DirectedPolymer.stepDistributionSupportAffineDimension_simpleSymmetric.md) · theorem · `DirectedPolymer.stepDistributionSupportAffineDimension_simpleSymmetric` · [map](DirectedPolymer.stepDistributionSupportAffineDimension_simpleSymmetric.md)
- [Theorem 2.3 · Summability of weighted collision probabilities](../results/DirectedPolymer.referenceWalkCollisionProbability_rpow_summable_iff_of_memLp.md) · theorem · `DirectedPolymer.referenceWalkCollisionProbability_rpow_summable_iff_of_memLp` · [map](DirectedPolymer.referenceWalkCollisionProbability_rpow_summable_iff_of_memLp.md)
- [Theorem 2.2 · Finite collision sum for simple symmetric walks in dimension at least three](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_simpleSymmetric_lt_top.md) · theorem · `DirectedPolymer.referenceWalkCollisionGreenFunction_simpleSymmetric_lt_top` · [map](DirectedPolymer.referenceWalkCollisionGreenFunction_simpleSymmetric_lt_top.md)
- [Theorem 2.17 · Finite time-weighted collision sum for simple symmetric walks in d ≥ 5](../results/DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_first_moment_summable.md) · theorem · `DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_first_moment_summable` · [map](DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_first_moment_summable.md)
- [Theorem 2.11 · Finite collision sum in affine dimension at least three](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_lt_top.md) · theorem · `DirectedPolymer.referenceWalkCollisionGreenFunction_lt_top` · [map](DirectedPolymer.referenceWalkCollisionGreenFunction_lt_top.md)
- [Theorem 2.19 · Gaussian upper bound for transition probabilities](../results/DirectedPolymer.referenceWalkTransitionProbability_gaussian_upper.md) · theorem · `DirectedPolymer.referenceWalkTransitionProbability_gaussian_upper` · [map](DirectedPolymer.referenceWalkTransitionProbability_gaussian_upper.md)
- [Theorem 2.9 · Sufficient condition for summability of weighted collision probabilities](../results/DirectedPolymer.referenceWalkCollisionProbability_rpow_summable.md) · theorem · `DirectedPolymer.referenceWalkCollisionProbability_rpow_summable` · [map](DirectedPolymer.referenceWalkCollisionProbability_rpow_summable.md)
- [Theorem 2.12 · Finite time-weighted collision sum in affine dimension at least five](../results/DirectedPolymer.referenceWalkCollisionProbability_first_moment_summable.md) · theorem · `DirectedPolymer.referenceWalkCollisionProbability_first_moment_summable` · [map](DirectedPolymer.referenceWalkCollisionProbability_first_moment_summable.md)
- [Theorem 2.15 · Transition bound for simple symmetric walk](../results/DirectedPolymer.referenceWalkTransitionProbability_simpleSymmetric_upper.md) · theorem · `DirectedPolymer.referenceWalkTransitionProbability_simpleSymmetric_upper` · [map](DirectedPolymer.referenceWalkTransitionProbability_simpleSymmetric_upper.md)
- [Theorem 2.8 · Transition bound in terms of affine dimension](../results/DirectedPolymer.referenceWalkTransitionProbability_upper.md) · theorem · `DirectedPolymer.referenceWalkTransitionProbability_upper` · [map](DirectedPolymer.referenceWalkTransitionProbability_upper.md)
- [Theorem 2.18 · Two-sided bounds on the probability of meeting at a fixed time](../results/DirectedPolymer.referenceWalkCollisionProbability_two_sided_of_memLp.md) · theorem · `DirectedPolymer.referenceWalkCollisionProbability_two_sided_of_memLp` · [map](DirectedPolymer.referenceWalkCollisionProbability_two_sided_of_memLp.md)
- [Theorem 2.16 · Weighted collision sum for simple symmetric walk](../results/DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_rpow_summable.md) · theorem · `DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_rpow_summable` · [map](DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_rpow_summable.md)

### Second moments and convergence

- [Theorem 4.21 · Asymptotic ratio of the mean squared error to the tail sum of collision probabilities](../results/DirectedPolymer.normalizedPointToPlane_tendsto_mean_square_error_div_collision_tail.md) · theorem · `DirectedPolymer.normalizedPointToPlane_tendsto_mean_square_error_div_collision_tail` · [map](DirectedPolymer.normalizedPointToPlane_tendsto_mean_square_error_div_collision_tail.md)
- [Theorem 4.22 · Two-sided power bounds for the mean squared error](../results/DirectedPolymer.normalizedPointToPlane_mean_square_error_two_sided_of_memLp.md) · theorem · `DirectedPolymer.normalizedPointToPlane_mean_square_error_two_sided_of_memLp` · [map](DirectedPolymer.normalizedPointToPlane_mean_square_error_two_sided_of_memLp.md)

### Free energy and critical points

- [Theorem 5.46 · Positive thresholds in affine dimension at least three](../results/DirectedPolymer.criticalInverseTemperatures_pos_of_three_le_supportAffineDimension.md) · theorem · `DirectedPolymer.criticalInverseTemperatures_pos_of_three_le_supportAffineDimension` · [map](DirectedPolymer.criticalInverseTemperatures_pos_of_three_le_supportAffineDimension.md)

### Collision and entropy criteria

- [Theorem 10.8 · Affine dimension criterion for recurrent collisions with finite step variance](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_eq_top_iff_of_memLp.md) · theorem · `DirectedPolymer.referenceWalkCollisionGreenFunction_eq_top_iff_of_memLp` · [map](DirectedPolymer.referenceWalkCollisionGreenFunction_eq_top_iff_of_memLp.md)

### Invariance principles and Brownian motion

- [Theorem 17.36 · Rate of convergence in mean of Wₙ in the L² regime](../results/DirectedPolymer.normalizedPointToPlane_mean_abs_error_le_of_second_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlane_mean_abs_error_le_of_second_moment` · [map](DirectedPolymer.normalizedPointToPlane_mean_abs_error_le_of_second_moment.md)
- [Theorem 17.39 · Almost sure Brownian limit of infinite-volume polymer laws for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · theorem · `DirectedPolymer.simpleSymmetric_ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment` · [map](DirectedPolymer.simpleSymmetric_ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)
- [Theorem 17.38 · Almost sure Brownian limit of finite-volume polymer laws for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · theorem · `DirectedPolymer.simpleSymmetric_ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment` · [map](DirectedPolymer.simpleSymmetric_ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)
- [Theorem 17.3 · Almost sure Brownian limit of finite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · theorem · `DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment` · [map](DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)
- [Theorem 17.37 · Almost sure Brownian limit of infinite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · theorem · `DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment` · [map](DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)

### Changes of measure and negative free energy

- [Theorem 19.32 · Weak disorder at the critical inverse temperature for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature.md) · theorem · `DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature` · [map](DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature.md)
- [Theorem 19.3 · Strong and very strong disorder for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md) · theorem · `DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg` · [map](DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
