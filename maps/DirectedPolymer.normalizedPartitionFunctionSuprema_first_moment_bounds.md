# Theorem 19.18 · Almost everywhere measurability and mean bounds for suprema of normalized partition functions — dependency map

[Interactive map](DirectedPolymer.normalizedPartitionFunctionSuprema_first_moment_bounds.html) · [Dependency data](DirectedPolymer.normalizedPartitionFunctionSuprema_first_moment_bounds.json) · [Theorem 19.18 · Almost everywhere measurability and mean bounds for suprema of normalized partition functions](../results/DirectedPolymer.normalizedPartitionFunctionSuprema_first_moment_bounds.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.A1
#check DirectedPolymer.normalizedPartitionFunctionSuprema_first_moment_bounds
```

One import loads the prerequisites. Use the given walk law, an independent environment of common law ν and an admissible β. Fix the starting site unless the bound explicitly ranges over starts.

Both suprema are almost everywhere measurable. At horizon L the expected point-to-point supremum is at least one and at most the expected point-to-plane supremum, which is at most L + 1.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Almost everywhere measurability and mean bounds for suprema of normalized partition functions” uses “Supremum of the normalized point-to-plane partition function up to a fixed time”.

“Almost everywhere measurability and mean bounds for suprema of normalized partition functions” uses “Supremum of the normalized point-to-point partition function over times and endpoints”.

“Almost everywhere measurability and mean bounds for suprema of normalized partition functions” uses “First moment with a free endpoint”.

“First moment with a free endpoint” uses “Normalized partition function with a free endpoint”.

## All indexed dependencies (21)

### Named in the type

- [Definition 19.16 · Supremum of the normalized point-to-plane partition function up to a fixed time](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionSupremum.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunctionSupremum` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunctionSupremum.md)
- [Definition 19.17 · Supremum of the normalized point-to-point partition function over times and endpoints](../results/DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum.md) · definition · `DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum` · [map](DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.14 · Gibbs weight at a single site](../results/DirectedPolymer.gibbsFactor.md) · definition · `DirectedPolymer.gibbsFactor` · [map](DirectedPolymer.gibbsFactor.md)
- [Definition 1.55 · Normalized partition function with a fixed endpoint](../results/DirectedPolymer.normalizedPointToPointPartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPointPartitionFunction` · [map](DirectedPolymer.normalizedPointToPointPartitionFunction.md)
- [Definition 1.3 · Normalized partition function with a free endpoint](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction.md)
- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

### Additional ingredients in the proof

- [Theorem 1.18 · Point-to-point partition function at zero duration](../results/DirectedPolymer.pointToPointPartitionFunction_zero_duration.md) · theorem · `DirectedPolymer.pointToPointPartitionFunction_zero_duration` · [map](DirectedPolymer.pointToPointPartitionFunction_zero_duration.md)
- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)
- [Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · definition · `DirectedPolymer.annealedFreeEnergy` · [map](DirectedPolymer.annealedFreeEnergy.md)
- [Theorem 1.60 · Mean normalized point-to-plane partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md)
- [Definition 1.54 · Field of normalized site weights](../results/DirectedPolymer.normalizedGibbsFactor.md) · definition · `DirectedPolymer.normalizedGibbsFactor` · [map](DirectedPolymer.normalizedGibbsFactor.md)
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Definition 3.12 · Space and time shifts of the environment](../results/DirectedPolymer.environmentShift.md) · definition · `DirectedPolymer.environmentShift` · [map](DirectedPolymer.environmentShift.md)
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum` · [map](DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)
- [Theorem 3.16 · Translation of normalized partition functions](../results/DirectedPolymer.normalizedPartitionFunctions_environmentShift.md) · theorem · `DirectedPolymer.normalizedPartitionFunctions_environmentShift` · [map](DirectedPolymer.normalizedPartitionFunctions_environmentShift.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 19.24 · Uniform comparison of expected point-to-plane and point-to-point suprema](../results/DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison_uniform.md) · theorem · `DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison_uniform` · [map](DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison_uniform.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
