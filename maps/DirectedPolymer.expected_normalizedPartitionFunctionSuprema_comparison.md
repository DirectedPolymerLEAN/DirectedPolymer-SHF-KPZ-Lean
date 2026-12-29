# Theorem 19.25 · Comparison of expected partition function suprema for a fixed walk — dependency map

[Interactive map](DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison.html) · [Dependency data](DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison.json) · [Theorem 19.25 · Comparison of expected partition function suprema for a fixed walk](../results/DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.B5
#check DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison
```

One import loads the prerequisites. Use the given walk law, an independent environment of common law ν and an admissible β. Fix the starting site unless the bound explicitly ranges over starts.

For a fixed walk with σ(β)² G > 1, the expected point-to-plane supremum is at most a finite constant times the expected point-to-point supremum. The constant can depend on the walk, disorder law and β. It is uniform in the probability space carrying the disorder, starting time, starting site and horizon.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Comparison of expected partition function suprema for a fixed walk” shares an internal proof step with “Uniform comparison of expected point-to-plane and point-to-point suprema”. The public counterpart is outside the dependency count.

“Comparison of expected partition function suprema for a fixed walk” shares an internal proof step with “Identities for the truncated collision Green function”. The public counterpart is outside the dependency count.

“Comparison of expected partition function suprema for a fixed walk” uses “Meeting probabilities for different starting sites”.

The internal step shared with “Uniform comparison of expected point-to-plane and point-to-point suprema” uses “Truncated collision Green function”.

“Meeting probabilities for different starting sites” uses “Collision Green function for two starting sites”.

The internal step shared with “Identities for the truncated collision Green function” uses “Truncated collision Green function”.

## All indexed dependencies (34)

### Named in the type

- [Definition 4.6 · Collision Green function](../results/DirectedPolymer.referenceWalkCollisionGreenFunction.md) · definition · `DirectedPolymer.referenceWalkCollisionGreenFunction` · [map](DirectedPolymer.referenceWalkCollisionGreenFunction.md)
- [Definition 19.16 · Supremum of the normalized point-to-plane partition function up to a fixed time](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionSupremum.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunctionSupremum` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunctionSupremum.md)
- [Definition 19.17 · Supremum of the normalized point-to-point partition function over times and endpoints](../results/DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum.md) · definition · `DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum` · [map](DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 4.7 · Variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeightVariance.md) · definition · `DirectedPolymer.normalizedDisorderWeightVariance` · [map](DirectedPolymer.normalizedDisorderWeightVariance.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)
- [Definition 1.14 · Gibbs weight at a single site](../results/DirectedPolymer.gibbsFactor.md) · definition · `DirectedPolymer.gibbsFactor` · [map](DirectedPolymer.gibbsFactor.md)
- [Definition 4.5 · Meeting probability at a fixed time](../results/DirectedPolymer.referenceWalkCollisionProbability.md) · definition · `DirectedPolymer.referenceWalkCollisionProbability` · [map](DirectedPolymer.referenceWalkCollisionProbability.md)
- [Definition 1.55 · Normalized partition function with a fixed endpoint](../results/DirectedPolymer.normalizedPointToPointPartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPointPartitionFunction` · [map](DirectedPolymer.normalizedPointToPointPartitionFunction.md)
- [Definition 1.3 · Normalized partition function with a free endpoint](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction.md)
- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

### Additional ingredients in the proof

- [Theorem 1.18 · Point-to-point partition function at zero duration](../results/DirectedPolymer.pointToPointPartitionFunction_zero_duration.md) · theorem · `DirectedPolymer.pointToPointPartitionFunction_zero_duration` · [map](DirectedPolymer.pointToPointPartitionFunction_zero_duration.md)
- [Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · definition · `DirectedPolymer.annealedFreeEnergy` · [map](DirectedPolymer.annealedFreeEnergy.md)
- [Definition 13.5 · Collision Green function for two starting sites](../results/DirectedPolymer.referenceWalkCollisionGreenFunctionFromSites.md) · definition · `DirectedPolymer.referenceWalkCollisionGreenFunctionFromSites` · [map](DirectedPolymer.referenceWalkCollisionGreenFunctionFromSites.md)
- [Definition 4.4 · Collision count at positive times](../results/DirectedPolymer.pathCollisionLocalTime.md) · definition · `DirectedPolymer.pathCollisionLocalTime` · [map](DirectedPolymer.pathCollisionLocalTime.md)
- [Theorem 1.20 · Concatenation with fixed endpoints](../results/DirectedPolymer.pointToPointPartitionFunction_concatenation.md) · theorem · `DirectedPolymer.pointToPointPartitionFunction_concatenation` · [map](DirectedPolymer.pointToPointPartitionFunction_concatenation.md)
- [Definition 2.4 · Increment law of the difference walk](../results/DirectedPolymer.differenceStepDistribution.md) · definition · `DirectedPolymer.differenceStepDistribution` · [map](DirectedPolymer.differenceStepDistribution.md)
- [Theorem 1.60 · Mean normalized point-to-plane partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md)
- [Definition 13.6 · Meeting count for paths of different lengths](../results/DirectedPolymer.pathCollisionLocalTimeFromSites.md) · definition · `DirectedPolymer.pathCollisionLocalTimeFromSites` · [map](DirectedPolymer.pathCollisionLocalTimeFromSites.md)
- [Theorem 13.8 · Meeting probability via the transition law of the difference walk](../results/DirectedPolymer.referenceWalkCollisionProbabilityFromSites_identities_and_bound.md) · theorem · `DirectedPolymer.referenceWalkCollisionProbabilityFromSites_identities_and_bound` · [map](DirectedPolymer.referenceWalkCollisionProbabilityFromSites_identities_and_bound.md)
- [Theorem 4.8 · Meeting probability from transition probabilities](../results/DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq.md) · theorem · `DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq` · [map](DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq.md)
- [Definition 1.54 · Field of normalized site weights](../results/DirectedPolymer.normalizedGibbsFactor.md) · definition · `DirectedPolymer.normalizedGibbsFactor` · [map](DirectedPolymer.normalizedGibbsFactor.md)
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Definition 13.4 · Meeting probability at a fixed time from two starting sites](../results/DirectedPolymer.referenceWalkCollisionProbabilityFromSites.md) · definition · `DirectedPolymer.referenceWalkCollisionProbabilityFromSites` · [map](DirectedPolymer.referenceWalkCollisionProbabilityFromSites.md)
- [Definition 3.12 · Space and time shifts of the environment](../results/DirectedPolymer.environmentShift.md) · definition · `DirectedPolymer.environmentShift` · [map](DirectedPolymer.environmentShift.md)
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum` · [map](DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)
- [Definition 1.56 · Transition probability of the reference walk](../results/DirectedPolymer.referenceWalkTransitionProbability.md) · definition · `DirectedPolymer.referenceWalkTransitionProbability` · [map](DirectedPolymer.referenceWalkTransitionProbability.md)
- [Theorem 3.16 · Translation of normalized partition functions](../results/DirectedPolymer.normalizedPartitionFunctions_environmentShift.md) · theorem · `DirectedPolymer.normalizedPartitionFunctions_environmentShift` · [map](DirectedPolymer.normalizedPartitionFunctions_environmentShift.md)
- [Definition 19.22 · Truncated collision Green function](../results/DirectedPolymer.truncatedCollisionGreenFunction.md) · definition · `DirectedPolymer.truncatedCollisionGreenFunction` · [map](DirectedPolymer.truncatedCollisionGreenFunction.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 19.24 · Uniform comparison of expected point-to-plane and point-to-point suprema](../results/DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison_uniform.md) · theorem · `DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison_uniform` · [map](DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison_uniform.md)
- [Theorem 19.26 · Infinite expectation of the supremum of normalized point-to-point partition functions](../results/DirectedPolymer.expected_normalizedPointToPointPartitionFunctionSupremum_eq_top.md) · theorem · `DirectedPolymer.expected_normalizedPointToPointPartitionFunctionSupremum_eq_top` · [map](DirectedPolymer.expected_normalizedPointToPointPartitionFunctionSupremum_eq_top.md)
- [Theorem 19.23 · Identities for the truncated collision Green function](../results/DirectedPolymer.truncatedCollisionGreenFunction_identities.md) · theorem · `DirectedPolymer.truncatedCollisionGreenFunction_identities` · [map](DirectedPolymer.truncatedCollisionGreenFunction_identities.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
