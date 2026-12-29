# Theorem 4.14 · Collision criterion for convergence in L² — dependency map

[Interactive map](DirectedPolymer.normalizedPointToPlane_tendsto_L2_iff_variance_mul_green_lt_one.html) · [Dependency data](DirectedPolymer.normalizedPointToPlane_tendsto_L2_iff_variance_mul_green_lt_one.json) · [Theorem 4.14 · Collision criterion for convergence in L²](../results/DirectedPolymer.normalizedPointToPlane_tendsto_L2_iff_variance_mul_green_lt_one.md)

## Using the theorem

```lean
import DirectedPolymer.PredictiveOverlapAndSecondMoments
#check DirectedPolymer.normalizedPointToPlane_tendsto_L2_iff_variance_mul_green_lt_one
```

One import loads the prerequisites. Fix the starting time m and site x.

Every Wₙ and W∞ belongs to L² and ‖Wₙ − W∞‖₂ → 0 if and only if σ(β)² G < 1.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“The exact condition for convergence in L²” uses “Bounded second moments and convergence in L²”.

“The exact condition for convergence in L²” uses “The sharp second-moment criterion”.

“Bounded second moments and convergence in L²” uses “Almost sure convergence to a finite limit”.

“The sharp second-moment criterion” uses “Two paths in the same environment”.

## All indexed dependencies (32)

### Named in the type

- [Definition 4.6 · Collision Green function](../results/DirectedPolymer.referenceWalkCollisionGreenFunction.md) · definition · `DirectedPolymer.referenceWalkCollisionGreenFunction` · [map](DirectedPolymer.referenceWalkCollisionGreenFunction.md)
- [Definition 3.21 · Lower limit of the normalized partition functions](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit.md)
- [Definition 1.3 · Normalized partition function with a free endpoint](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 3.12 · Space and time shifts of the environment](../results/DirectedPolymer.environmentShift.md) · definition · `DirectedPolymer.environmentShift` · [map](DirectedPolymer.environmentShift.md)
- [Definition 4.7 · Variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeightVariance.md) · definition · `DirectedPolymer.normalizedDisorderWeightVariance` · [map](DirectedPolymer.normalizedDisorderWeightVariance.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)
- [Definition 1.14 · Gibbs weight at a single site](../results/DirectedPolymer.gibbsFactor.md) · definition · `DirectedPolymer.gibbsFactor` · [map](DirectedPolymer.gibbsFactor.md)
- [Definition 4.5 · Meeting probability at a fixed time](../results/DirectedPolymer.referenceWalkCollisionProbability.md) · definition · `DirectedPolymer.referenceWalkCollisionProbability` · [map](DirectedPolymer.referenceWalkCollisionProbability.md)
- [Definition 1.55 · Normalized partition function with a fixed endpoint](../results/DirectedPolymer.normalizedPointToPointPartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPointPartitionFunction` · [map](DirectedPolymer.normalizedPointToPointPartitionFunction.md)
- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

### Additional ingredients in the proof

- [Theorem 1.63 · Real-valued martingale version of the normalized partition function](../results/DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction.md) · theorem · `DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction.md)
- [Theorem 3.17 · Shift invariance of the disorder law](../results/DirectedPolymer.environmentShift_preserves_iid_law.md) · theorem · `DirectedPolymer.environmentShift_preserves_iid_law` · [map](DirectedPolymer.environmentShift_preserves_iid_law.md)
- [Theorem 3.22 · Almost sure convergence of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit.md)
- [Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · definition · `DirectedPolymer.annealedFreeEnergy` · [map](DirectedPolymer.annealedFreeEnergy.md)
- [Theorem 4.2 · Bounded second moments and convergence in L²](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_bounded_second_moments_iff_tendsto_L2.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_bounded_second_moments_iff_tendsto_L2` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_bounded_second_moments_iff_tendsto_L2.md)
- [Definition 4.4 · Collision count at positive times](../results/DirectedPolymer.pathCollisionLocalTime.md) · definition · `DirectedPolymer.pathCollisionLocalTime` · [map](DirectedPolymer.pathCollisionLocalTime.md)
- [Theorem 1.21 · Concatenation with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction_concatenation.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_concatenation` · [map](DirectedPolymer.pointToPlanePartitionFunction_concatenation.md)
- [Theorem 1.60 · Mean normalized point-to-plane partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md)
- [Definition 1.57 · Disorder filtration](../results/DirectedPolymer.disorderFiltration.md) · definition · `DirectedPolymer.disorderFiltration` · [map](DirectedPolymer.disorderFiltration.md)
- [Definition 1.54 · Field of normalized site weights](../results/DirectedPolymer.normalizedGibbsFactor.md) · definition · `DirectedPolymer.normalizedGibbsFactor` · [map](DirectedPolymer.normalizedGibbsFactor.md)
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum` · [map](DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)
- [Theorem 1.62 · Martingale property of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property.md)
- [Theorem 4.1 · Sharp second-moment criterion](../results/DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion.md) · theorem · `DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion` · [map](DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion.md)
- [Theorem 3.16 · Translation of normalized partition functions](../results/DirectedPolymer.normalizedPartitionFunctions_environmentShift.md) · theorem · `DirectedPolymer.normalizedPartitionFunctions_environmentShift` · [map](DirectedPolymer.normalizedPartitionFunctions_environmentShift.md)
- [Theorem 4.10 · Second moment from the collision count](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_second_moment_eq_collision_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_second_moment_eq_collision_moment` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_second_moment_eq_collision_moment.md)

## Used by (2)

### Spatial covariance and meetings of two paths

- [Theorem 13.2 · Spatial covariance decay uniform over both durations](../results/DirectedPolymer.normalizedPointToPlane_covariance_tendsto_zero_uniformly.md) · theorem · `DirectedPolymer.normalizedPointToPlane_covariance_tendsto_zero_uniformly` · [map](DirectedPolymer.normalizedPointToPlane_covariance_tendsto_zero_uniformly.md)
- [Theorem 13.11 · Limiting spatial covariance and a finite-time error bound](../results/DirectedPolymer.normalizedPointToPlane_covariance_limit_and_error.md) · theorem · `DirectedPolymer.normalizedPointToPlane_covariance_limit_and_error` · [map](DirectedPolymer.normalizedPointToPlane_covariance_limit_and_error.md)

## Common internal steps outside the counts

- [Theorem 4.17 · Supremum of the mean squared deviation of Wₙ from one](../results/DirectedPolymer.normalizedPointToPlane_iSup_mean_square_deviation_from_one.md) · theorem · `DirectedPolymer.normalizedPointToPlane_iSup_mean_square_deviation_from_one` · [map](DirectedPolymer.normalizedPointToPlane_iSup_mean_square_deviation_from_one.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
