# Theorem 2.3 · Summability of weighted collision probabilities — dependency map

[Interactive map](DirectedPolymer.referenceWalkCollisionProbability_rpow_summable_iff_of_memLp.html) · [Dependency data](DirectedPolymer.referenceWalkCollisionProbability_rpow_summable_iff_of_memLp.json) · [Theorem 2.3 · Summability of weighted collision probabilities](../results/DirectedPolymer.referenceWalkCollisionProbability_rpow_summable_iff_of_memLp.md)

## Using the theorem

```lean
import DirectedPolymer.WeightedCollisionSummability
#check DirectedPolymer.referenceWalkCollisionProbability_rpow_summable_iff_of_memLp
```

One import loads the prerequisites. Fix a step law with square-integrable coordinates and let d′ be its support’s affine dimension.

Let rₙ be the probability that two independent walks starting at the origin meet at time n. If each step coordinate has finite second moment, the series with terms n^q rₙ over positive integers n converges exactly when q < d′/2 − 1. Here q is real and d′ is the affine dimension of the step support. At equality the series diverges.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Exact summability threshold for weighted collisions” uses “Two-sided bounds on the probability of meeting at a fixed time”.

“Exact summability threshold for weighted collisions” uses “Summability of weighted meeting probabilities”.

“Two-sided bounds on the probability of meeting at a fixed time” uses “Transition bound in the affine dimension”.

“Two-sided bounds on the probability of meeting at a fixed time” uses “Meeting probability from transition probabilities”.

“Summability of weighted meeting probabilities” uses “Meeting probability from transition probabilities”.

“Summability of weighted meeting probabilities” uses “Affine dimension of the step support”.

## All indexed dependencies (11)

### Named in the type

- [Definition 2.1 · Affine dimension of the step support](../results/DirectedPolymer.stepDistributionSupportAffineDimension.md) · definition · `DirectedPolymer.stepDistributionSupportAffineDimension` · [map](DirectedPolymer.stepDistributionSupportAffineDimension.md)
- [Definition 4.5 · Meeting probability at a fixed time](../results/DirectedPolymer.referenceWalkCollisionProbability.md) · definition · `DirectedPolymer.referenceWalkCollisionProbability` · [map](DirectedPolymer.referenceWalkCollisionProbability.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)

### Additional ingredients in the proof

- [Theorem 4.8 · Meeting probability from transition probabilities](../results/DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq.md) · theorem · `DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq` · [map](DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq.md)
- [Theorem 2.9 · Sufficient condition for summability of weighted collision probabilities](../results/DirectedPolymer.referenceWalkCollisionProbability_rpow_summable.md) · theorem · `DirectedPolymer.referenceWalkCollisionProbability_rpow_summable` · [map](DirectedPolymer.referenceWalkCollisionProbability_rpow_summable.md)
- [Theorem 2.8 · Transition bound in terms of affine dimension](../results/DirectedPolymer.referenceWalkTransitionProbability_upper.md) · theorem · `DirectedPolymer.referenceWalkTransitionProbability_upper` · [map](DirectedPolymer.referenceWalkTransitionProbability_upper.md)
- [Definition 1.56 · Transition probability of the reference walk](../results/DirectedPolymer.referenceWalkTransitionProbability.md) · definition · `DirectedPolymer.referenceWalkTransitionProbability` · [map](DirectedPolymer.referenceWalkTransitionProbability.md)
- [Theorem 2.18 · Two-sided bounds on the probability of meeting at a fixed time](../results/DirectedPolymer.referenceWalkCollisionProbability_two_sided_of_memLp.md) · theorem · `DirectedPolymer.referenceWalkCollisionProbability_two_sided_of_memLp` · [map](DirectedPolymer.referenceWalkCollisionProbability_two_sided_of_memLp.md)

## Used by (10)

### Second moments and convergence

- [Theorem 4.21 · Asymptotic ratio of the mean squared error to the tail sum of collision probabilities](../results/DirectedPolymer.normalizedPointToPlane_tendsto_mean_square_error_div_collision_tail.md) · theorem · `DirectedPolymer.normalizedPointToPlane_tendsto_mean_square_error_div_collision_tail` · [map](DirectedPolymer.normalizedPointToPlane_tendsto_mean_square_error_div_collision_tail.md)
- [Theorem 4.22 · Two-sided power bounds for the mean squared error](../results/DirectedPolymer.normalizedPointToPlane_mean_square_error_two_sided_of_memLp.md) · theorem · `DirectedPolymer.normalizedPointToPlane_mean_square_error_two_sided_of_memLp` · [map](DirectedPolymer.normalizedPointToPlane_mean_square_error_two_sided_of_memLp.md)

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
