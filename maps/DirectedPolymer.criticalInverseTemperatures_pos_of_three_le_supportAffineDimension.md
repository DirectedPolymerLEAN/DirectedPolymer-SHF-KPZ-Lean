# Theorem 5.46 · Positive thresholds in affine dimension at least three — dependency map

[Interactive map](DirectedPolymer.criticalInverseTemperatures_pos_of_three_le_supportAffineDimension.html) · [Dependency data](DirectedPolymer.criticalInverseTemperatures_pos_of_three_le_supportAffineDimension.json) · [Theorem 5.46 · Positive thresholds in affine dimension at least three](../results/DirectedPolymer.criticalInverseTemperatures_pos_of_three_le_supportAffineDimension.md)

## Using the theorem

```lean
import DirectedPolymer.FreeEnergyAndL2
#check DirectedPolymer.criticalInverseTemperatures_pos_of_three_le_supportAffineDimension
```

One import loads the prerequisites. The variance σ(β)² may be infinite. The second-moment and weak-disorder thresholds β₂ and β_(c) refer to nonnegative inverse temperatures. G counts meetings after time zero.

Let d′ be the affine dimension of the support of the step law. If d′ ≥ 3 and E[exp(aω)] is finite for some a > 0, then β₂ and β_(c) are both positive. No moment assumption on the increments or nonconstancy of the disorder is required.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Positive thresholds in affine dimension at least three” uses “Finiteness of the collision sum”.

“Positive thresholds in affine dimension at least three” uses “A sufficient condition for weak disorder”.

“Positive thresholds in affine dimension at least three” shares an internal proof step with “The second-moment threshold is at most the weak-disorder threshold”. The public counterpart is outside the dependency count.

“Finiteness of the collision sum” uses “Meeting probability from transition probabilities”.

“A sufficient condition for weak disorder” uses “Uniform integrability and the disorder phase”.

The internal step shared with “The second-moment threshold is at most the weak-disorder threshold” uses “Critical inverse temperature for weak disorder”.

## All indexed dependencies (40)

### Named in the type

- [Definition 2.1 · Affine dimension of the step support](../results/DirectedPolymer.stepDistributionSupportAffineDimension.md) · definition · `DirectedPolymer.stepDistributionSupportAffineDimension` · [map](DirectedPolymer.stepDistributionSupportAffineDimension.md)
- [Definition 3.4 · Critical inverse temperature for weak disorder](../results/DirectedPolymer.criticalInverseTemperature.md) · definition · `DirectedPolymer.criticalInverseTemperature` · [map](DirectedPolymer.criticalInverseTemperature.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 5.34 · Critical inverse temperature for bounded second moments](../results/DirectedPolymer.l2CriticalInverseTemperature.md) · definition · `DirectedPolymer.l2CriticalInverseTemperature` · [map](DirectedPolymer.l2CriticalInverseTemperature.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)
- [Definition 4.6 · Collision Green function](../results/DirectedPolymer.referenceWalkCollisionGreenFunction.md) · definition · `DirectedPolymer.referenceWalkCollisionGreenFunction` · [map](DirectedPolymer.referenceWalkCollisionGreenFunction.md)
- [Definition 1.14 · Gibbs weight at a single site](../results/DirectedPolymer.gibbsFactor.md) · definition · `DirectedPolymer.gibbsFactor` · [map](DirectedPolymer.gibbsFactor.md)
- [Definition 4.5 · Meeting probability at a fixed time](../results/DirectedPolymer.referenceWalkCollisionProbability.md) · definition · `DirectedPolymer.referenceWalkCollisionProbability` · [map](DirectedPolymer.referenceWalkCollisionProbability.md)
- [Definition 1.55 · Normalized partition function with a fixed endpoint](../results/DirectedPolymer.normalizedPointToPointPartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPointPartitionFunction` · [map](DirectedPolymer.normalizedPointToPointPartitionFunction.md)
- [Definition 1.3 · Normalized partition function with a free endpoint](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction.md)
- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)
- [Definition 4.7 · Variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeightVariance.md) · definition · `DirectedPolymer.normalizedDisorderWeightVariance` · [map](DirectedPolymer.normalizedDisorderWeightVariance.md)
- [Definition 3.1 · Weak disorder](../results/DirectedPolymer.WeakDisorder.md) · definition · `DirectedPolymer.WeakDisorder` · [map](DirectedPolymer.WeakDisorder.md)

### Additional ingredients in the proof

- [Theorem 1.63 · Real-valued martingale version of the normalized partition function](../results/DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction.md) · theorem · `DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction.md)
- [Theorem 4.13 · Weak disorder under the second-moment condition](../results/DirectedPolymer.normalizedPointToPlane_second_moment_bound_and_weakDisorder.md) · theorem · `DirectedPolymer.normalizedPointToPlane_second_moment_bound_and_weakDisorder` · [map](DirectedPolymer.normalizedPointToPlane_second_moment_bound_and_weakDisorder.md)
- [Theorem 3.22 · Almost sure convergence of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit.md)
- [Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · definition · `DirectedPolymer.annealedFreeEnergy` · [map](DirectedPolymer.annealedFreeEnergy.md)
- [Theorem 3.25 · Maximal and fractional moments in strong disorder](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_strong_disorder_consequences.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_strong_disorder_consequences` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_strong_disorder_consequences.md)
- [Definition 4.4 · Collision count at positive times](../results/DirectedPolymer.pathCollisionLocalTime.md) · definition · `DirectedPolymer.pathCollisionLocalTime` · [map](DirectedPolymer.pathCollisionLocalTime.md)
- [Theorem 1.21 · Concatenation with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction_concatenation.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_concatenation` · [map](DirectedPolymer.pointToPlanePartitionFunction_concatenation.md)
- [Theorem 2.11 · Finite collision sum in affine dimension at least three](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_lt_top.md) · theorem · `DirectedPolymer.referenceWalkCollisionGreenFunction_lt_top` · [map](DirectedPolymer.referenceWalkCollisionGreenFunction_lt_top.md)
- [Theorem 1.60 · Mean normalized point-to-plane partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md)
- [Definition 1.57 · Disorder filtration](../results/DirectedPolymer.disorderFiltration.md) · definition · `DirectedPolymer.disorderFiltration` · [map](DirectedPolymer.disorderFiltration.md)
- [Definition 3.21 · Lower limit of the normalized partition functions](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit.md)
- [Theorem 4.8 · Meeting probability from transition probabilities](../results/DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq.md) · theorem · `DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq` · [map](DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq.md)
- [Definition 1.54 · Field of normalized site weights](../results/DirectedPolymer.normalizedGibbsFactor.md) · definition · `DirectedPolymer.normalizedGibbsFactor` · [map](DirectedPolymer.normalizedGibbsFactor.md)
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Theorem 2.10 · Positivity of the collision sum](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_pos.md) · theorem · `DirectedPolymer.referenceWalkCollisionGreenFunction_pos` · [map](DirectedPolymer.referenceWalkCollisionGreenFunction_pos.md)
- [Definition 3.12 · Space and time shifts of the environment](../results/DirectedPolymer.environmentShift.md) · definition · `DirectedPolymer.environmentShift` · [map](DirectedPolymer.environmentShift.md)
- [Definition 3.13 · Strong disorder](../results/DirectedPolymer.StrongDisorder.md) · definition · `DirectedPolymer.StrongDisorder` · [map](DirectedPolymer.StrongDisorder.md)
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum` · [map](DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)
- [Theorem 1.62 · Martingale property of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property.md)
- [Definition 1.56 · Transition probability of the reference walk](../results/DirectedPolymer.referenceWalkTransitionProbability.md) · definition · `DirectedPolymer.referenceWalkTransitionProbability` · [map](DirectedPolymer.referenceWalkTransitionProbability.md)
- [Theorem 3.2 · Uniform integrability criterion for weak disorder](../results/DirectedPolymer.disorderPhases_iff_uniformIntegrable.md) · theorem · `DirectedPolymer.disorderPhases_iff_uniformIntegrable` · [map](DirectedPolymer.disorderPhases_iff_uniformIntegrable.md)
- [Theorem 4.9 · Finiteness of the variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance.md) · theorem · `DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance` · [map](DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 5.44 · The second-moment threshold is at most the weak-disorder threshold](../results/DirectedPolymer.l2CriticalInverseTemperature_le_criticalInverseTemperature.md) · theorem · `DirectedPolymer.l2CriticalInverseTemperature_le_criticalInverseTemperature` · [map](DirectedPolymer.l2CriticalInverseTemperature_le_criticalInverseTemperature.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
