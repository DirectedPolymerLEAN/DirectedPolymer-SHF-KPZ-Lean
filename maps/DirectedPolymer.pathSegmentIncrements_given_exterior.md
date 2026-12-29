# Theorem 6.18 · Bridge law of a segment given the exterior — dependency map

[Interactive map](DirectedPolymer.pathSegmentIncrements_given_exterior.html) · [Dependency data](DirectedPolymer.pathSegmentIncrements_given_exterior.json) · [Theorem 6.18 · Bridge law of a segment given the exterior](../results/DirectedPolymer.pathSegmentIncrements_given_exterior.md)

## Using the theorem

```lean
import DirectedPolymer.LocalizationAndBridges
#check DirectedPolymer.pathSegmentIncrements_given_exterior
```

One import loads the prerequisites. Keep fixed positive weights and ordered times. For each path probability use the positive finite normalizer for that terminal condition. Conditioning requires a positive-probability event.

Given the exterior increments and both boundary sites, the middle segment has the corresponding bridge law. The conditioning event must have positive probability. This applies to free and prescribed endpoints.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“The middle segment given the exterior” uses “Polymer bridge between two specified sites”.

“The middle segment given the exterior” uses “Increments of a segment”.

“The middle segment given the exterior” uses “The polymer law on paths”.

“Polymer bridge between two specified sites” uses “Partition function with a fixed endpoint”.

“Increments of a segment” uses “A finite sequence of increments”.

“The polymer law on paths” uses “Positivity with a free endpoint”.

## All indexed dependencies (13)

### Named in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 6.8 · Increments of a path segment](../results/DirectedPolymer.pathSegmentIncrements.md) · definition · `DirectedPolymer.pathSegmentIncrements` · [map](DirectedPolymer.pathSegmentIncrements.md)
- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Definition 6.7 · Polymer bridge between two specified sites](../results/DirectedPolymer.pointToPointPolymerMeasure.md) · definition · `DirectedPolymer.pointToPointPolymerMeasure` · [map](DirectedPolymer.pointToPointPolymerMeasure.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 1.13 · Polymer measure on paths](../results/DirectedPolymer.polymerMeasure.md) · definition · `DirectedPolymer.polymerMeasure` · [map](DirectedPolymer.polymerMeasure.md)

### Through terms in the type

- [Theorem 1.12 · Positivity of the point-to-plane partition function](../results/DirectedPolymer.pointToPlanePartitionFunction_pos.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_pos` · [map](DirectedPolymer.pointToPlanePartitionFunction_pos.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum` · [map](DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
