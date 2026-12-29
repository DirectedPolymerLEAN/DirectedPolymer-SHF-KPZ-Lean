# Theorem 6.17 · Conditional independence of three bridge segments — dependency map

[Interactive map](DirectedPolymer.pointToPointPolymerMeasure_filter_two_positions.html) · [Dependency data](DirectedPolymer.pointToPointPolymerMeasure_filter_two_positions.json) · [Theorem 6.17 · Conditional independence of three bridge segments](../results/DirectedPolymer.pointToPointPolymerMeasure_filter_two_positions.md)

## Using the theorem

```lean
import DirectedPolymer.LocalizationAndBridges
#check DirectedPolymer.pointToPointPolymerMeasure_filter_two_positions
```

One import loads the prerequisites. Keep fixed positive weights and ordered times. For each path probability use the positive finite normalizer for that terminal condition. Conditioning requires a positive-probability event.

Given two positions in a bridge, the three successive segments have the product of the corresponding bridge laws. The conditioning event must have positive probability.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Three segments inside a bridge” uses “Polymer bridge between two specified sites”.

“Three segments inside a bridge” uses “Increments of a segment”.

“Polymer bridge between two specified sites” uses “Partition function with a fixed endpoint”.

“Increments of a segment” uses “A finite sequence of increments”.

## All indexed dependencies (9)

### Named in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 6.8 · Increments of a path segment](../results/DirectedPolymer.pathSegmentIncrements.md) · definition · `DirectedPolymer.pathSegmentIncrements` · [map](DirectedPolymer.pathSegmentIncrements.md)
- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 6.7 · Polymer bridge between two specified sites](../results/DirectedPolymer.pointToPointPolymerMeasure.md) · definition · `DirectedPolymer.pointToPointPolymerMeasure` · [map](DirectedPolymer.pointToPointPolymerMeasure.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Through terms in the type

- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
