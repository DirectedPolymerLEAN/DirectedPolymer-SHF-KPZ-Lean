# Theorem 1.33 · Forward Markov property of the polymer — dependency map

[Interactive map](DirectedPolymer.polymerMeasure_future_given_past.html) · [Dependency data](DirectedPolymer.polymerMeasure_future_given_past.json) · [Theorem 1.33 · Forward Markov property of the polymer](../results/DirectedPolymer.polymerMeasure_future_given_past.md)

## Using the theorem

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.polymerMeasure_future_given_past
```

One import loads the prerequisites. Ordered times and positive weights. The relevant path or bridge law must have positive finite mass. Condition only on events of positive probability.

Condition on being at y at time s and on any event determined by increments up to s. If their intersection has positive probability, the remaining increments have the polymer law starting at (s,y) with the original terminal condition. The remaining partition function is positive and finite.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“The future given the past” uses “The polymer law under a terminal condition”.

“The future given the past” uses “Increments of a segment”.

“The polymer law under a terminal condition” uses “Choosing a terminal condition”.

“Increments of a segment” uses “A finite sequence of increments”.

## All indexed dependencies (15)

### Named in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.22 · Partition function with a terminal condition](../results/DirectedPolymer.partitionFunctionWithTerminalCondition.md) · definition · `DirectedPolymer.partitionFunctionWithTerminalCondition` · [map](DirectedPolymer.partitionFunctionWithTerminalCondition.md)
- [Definition 6.8 · Increments of a path segment](../results/DirectedPolymer.pathSegmentIncrements.md) · definition · `DirectedPolymer.pathSegmentIncrements` · [map](DirectedPolymer.pathSegmentIncrements.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 1.23 · Polymer law with a terminal condition](../results/DirectedPolymer.polymerMeasureWithTerminalCondition.md) · definition · `DirectedPolymer.polymerMeasureWithTerminalCondition` · [map](DirectedPolymer.polymerMeasureWithTerminalCondition.md)

### Through terms in the type

- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Definition 6.7 · Polymer bridge between two specified sites](../results/DirectedPolymer.pointToPointPolymerMeasure.md) · definition · `DirectedPolymer.pointToPointPolymerMeasure` · [map](DirectedPolymer.pointToPointPolymerMeasure.md)
- [Theorem 1.12 · Positivity of the point-to-plane partition function](../results/DirectedPolymer.pointToPlanePartitionFunction_pos.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_pos` · [map](DirectedPolymer.pointToPlanePartitionFunction_pos.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum` · [map](DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)
- [Definition 1.13 · Polymer measure on paths](../results/DirectedPolymer.polymerMeasure.md) · definition · `DirectedPolymer.polymerMeasure` · [map](DirectedPolymer.polymerMeasure.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
