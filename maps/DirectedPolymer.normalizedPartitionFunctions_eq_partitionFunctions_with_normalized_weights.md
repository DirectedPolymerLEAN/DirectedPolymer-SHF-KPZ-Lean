# Theorem 1.59 · Partition functions with normalized site weights — dependency map

[Interactive map](DirectedPolymer.normalizedPartitionFunctions_eq_partitionFunctions_with_normalized_weights.html) · [Dependency data](DirectedPolymer.normalizedPartitionFunctions_eq_partitionFunctions_with_normalized_weights.json) · [Theorem 1.59 · Partition functions with normalized site weights](../results/DirectedPolymer.normalizedPartitionFunctions_eq_partitionFunctions_with_normalized_weights.md)

## Using the theorem

```lean
import DirectedPolymer.RandomEnvironment
#check DirectedPolymer.normalizedPartitionFunctions_eq_partitionFunctions_with_normalized_weights
```

One import loads the prerequisites. The transition probability uses only the walk. The filtration records the field through a given time. Normalized weights require admissible β.

The normalized partition functions coincide with the general partition functions evaluated at normalized weights.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Two ways to normalize a partition function” uses “Normalized partition function with a free endpoint”.

“Two ways to normalize a partition function” uses “Partition function with a free endpoint”.

“Two ways to normalize a partition function” uses “Normalized weights throughout the field”.

“Normalized partition function with a free endpoint” uses “Normalized partition function with a fixed endpoint”.

“Partition function with a free endpoint” uses “Partition function with a fixed endpoint”.

“Normalized weights throughout the field” uses “A normalized site weight”.

## All indexed dependencies (13)

### Named in the type

- [Definition 1.55 · Normalized partition function with a fixed endpoint](../results/DirectedPolymer.normalizedPointToPointPartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPointPartitionFunction` · [map](DirectedPolymer.normalizedPointToPointPartitionFunction.md)
- [Definition 1.3 · Normalized partition function with a free endpoint](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction.md)
- [Definition 1.54 · Field of normalized site weights](../results/DirectedPolymer.normalizedGibbsFactor.md) · definition · `DirectedPolymer.normalizedGibbsFactor` · [map](DirectedPolymer.normalizedGibbsFactor.md)
- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)
- [Definition 1.14 · Gibbs weight at a single site](../results/DirectedPolymer.gibbsFactor.md) · definition · `DirectedPolymer.gibbsFactor` · [map](DirectedPolymer.gibbsFactor.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

## Used by (3)

### Martingales and disorder phases

- [Theorem 3.8 · Weak disorder at zero inverse temperature](../results/DirectedPolymer.weakDisorder_zero.md) · theorem · `DirectedPolymer.weakDisorder_zero` · [map](DirectedPolymer.weakDisorder_zero.md)

### Spatial covariance and meetings of two paths

- [Theorem 13.20 · Exponential collision and overlap bounds for Gaussian disorder](../results/DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian.md) · theorem · `DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian` · [map](DirectedPolymer.polymer_collision_exponential_moment_and_full_path_overlap_gaussian.md)

### Site weights, Gaussian disorder and concentration

- [Theorem 15.13 · Moment bounds for partition functions averaged over starting sites in Gaussian disorder](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_averaged_gaussian.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
