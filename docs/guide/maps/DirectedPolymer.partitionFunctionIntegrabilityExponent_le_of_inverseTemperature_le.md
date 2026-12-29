# Theorem 11.19 · Integrability exponent as a function of inverse temperature — dependency map

[Interactive map](DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_inverseTemperature_le.html) · [Dependency data](DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_inverseTemperature_le.json) · [Theorem 11.19 · Integrability exponent as a function of inverse temperature](../results/DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_inverseTemperature_le.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.PolymerComparisons.C7
#check DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_inverseTemperature_le
```

One import loads the prerequisites. Compare two nonnegative inverse temperatures in increasing order. Fix both the step law and the disorder law. Finiteness of the exponential moment at the larger inverse temperature implies finiteness at the smaller one.

Compare two nonnegative inverse temperatures in increasing order. Fix both the step law and the disorder law. Finiteness of the exponential moment at the larger inverse temperature implies finiteness at the smaller one. The integrability exponent is nonincreasing in nonnegative inverse temperature.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“How the integrability exponent depends on inverse temperature” shares an internal proof step with “Increasing inverse temperature increases convex order”. The public counterpart is outside the dependency count.

“How the integrability exponent depends on inverse temperature” shares an internal proof step with “Comparing the integrability exponents of two models”. The public counterpart is outside the dependency count.

“How the integrability exponent depends on inverse temperature” uses “Integrability exponent of the normalized partition function”.

The internal step shared with “Increasing inverse temperature increases convex order” uses “Truncated expectations decrease with inverse temperature”.

The internal step shared with “Comparing the integrability exponents of two models” uses “Convex order of probability measures”.

## All indexed dependencies (23)

### Named in the type

- [Definition 11.17 · Integrability exponent of the normalized partition function](../results/DirectedPolymer.partitionFunctionIntegrabilityExponent.md) · definition · `DirectedPolymer.partitionFunctionIntegrabilityExponent` · [map](DirectedPolymer.partitionFunctionIntegrabilityExponent.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Through terms in the type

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

### Additional ingredients in the proof

- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)
- [Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · definition · `DirectedPolymer.annealedFreeEnergy` · [map](DirectedPolymer.annealedFreeEnergy.md)
- [Definition 11.4 · Convex order of probability measures](../results/DirectedPolymer.ConvexOrder.md) · definition · `DirectedPolymer.ConvexOrder` · [map](DirectedPolymer.ConvexOrder.md)
- [Theorem 1.60 · Mean normalized point-to-plane partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md)
- [Definition 1.54 · Field of normalized site weights](../results/DirectedPolymer.normalizedGibbsFactor.md) · definition · `DirectedPolymer.normalizedGibbsFactor` · [map](DirectedPolymer.normalizedGibbsFactor.md)
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Theorem 1.12 · Positivity of the point-to-plane partition function](../results/DirectedPolymer.pointToPlanePartitionFunction_pos.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_pos` · [map](DirectedPolymer.pointToPlanePartitionFunction_pos.md)
- [Definition 3.12 · Space and time shifts of the environment](../results/DirectedPolymer.environmentShift.md) · definition · `DirectedPolymer.environmentShift` · [map](DirectedPolymer.environmentShift.md)
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum` · [map](DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)
- [Theorem 3.16 · Translation of normalized partition functions](../results/DirectedPolymer.normalizedPartitionFunctions_environmentShift.md) · theorem · `DirectedPolymer.normalizedPartitionFunctions_environmentShift` · [map](DirectedPolymer.normalizedPartitionFunctions_environmentShift.md)
- [Theorem 3.5 · Monotonicity of truncated means in inverse temperature](../results/DirectedPolymer.lintegral_min_normalizedPointToPlanePartitionFunction_le_of_inverseTemperature_le.md) · theorem · `DirectedPolymer.lintegral_min_normalizedPointToPlanePartitionFunction_le_of_inverseTemperature_le` · [map](DirectedPolymer.lintegral_min_normalizedPointToPlanePartitionFunction_le_of_inverseTemperature_le.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 11.2 · Convex order of normalized partition functions as inverse temperature varies](../results/DirectedPolymer.convexOrder_of_inverseTemperature_le.md) · theorem · `DirectedPolymer.convexOrder_of_inverseTemperature_le` · [map](DirectedPolymer.convexOrder_of_inverseTemperature_le.md)
- [Theorem 11.18 · Comparison of integrability exponents by convex order](../results/DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_convexOrder.md) · theorem · `DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_convexOrder` · [map](DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_convexOrder.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
