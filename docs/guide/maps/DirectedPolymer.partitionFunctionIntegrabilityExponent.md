# Definition 11.17 · Integrability exponent of the normalized partition function — dependency map

[Interactive map](DirectedPolymer.partitionFunctionIntegrabilityExponent.html) · [Dependency data](DirectedPolymer.partitionFunctionIntegrabilityExponent.json) · [Definition 11.17 · Integrability exponent of the normalized partition function](../results/DirectedPolymer.partitionFunctionIntegrabilityExponent.md)

## Using the definition

```lean
import DirectedPolymer.Frozen.PolymerComparisons.A3
#check DirectedPolymer.partitionFunctionIntegrabilityExponent
```

One import loads the prerequisites. Use a fixed increment law and a fixed disorder law at an admissible inverse temperature.

The integrability exponent is the supremum of the orders r ≥ 1 for which the moments of order r of W_n are bounded uniformly in n.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Integrability exponent of the normalized partition function” uses “Law of the normalized partition function”.

“Law of the normalized partition function” uses “Normalized partition function with a free endpoint”.

## All indexed dependencies (11)

### Named in the type

- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Additional ingredients in the construction

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.14 · Gibbs weight at a single site](../results/DirectedPolymer.gibbsFactor.md) · definition · `DirectedPolymer.gibbsFactor` · [map](DirectedPolymer.gibbsFactor.md)
- [Definition 11.10 · Law of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw.md)
- [Definition 1.55 · Normalized partition function with a fixed endpoint](../results/DirectedPolymer.normalizedPointToPointPartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPointPartitionFunction` · [map](DirectedPolymer.normalizedPointToPointPartitionFunction.md)
- [Definition 1.3 · Normalized partition function with a free endpoint](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction.md)
- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

## Used by (2)

### Convex order and disorder phases

- [Theorem 11.18 · Comparison of integrability exponents by convex order](../results/DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_convexOrder.md) · theorem · `DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_convexOrder` · [map](DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_convexOrder.md)
- [Theorem 11.19 · Integrability exponent as a function of inverse temperature](../results/DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_inverseTemperature_le.md) · theorem · `DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_inverseTemperature_le` · [map](DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_inverseTemperature_le.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
