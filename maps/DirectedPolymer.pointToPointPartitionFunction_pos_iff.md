# Theorem 6.12 · Reachable endpoints and positivity of the partition function — dependency map

[Interactive map](DirectedPolymer.pointToPointPartitionFunction_pos_iff.html) · [Dependency data](DirectedPolymer.pointToPointPartitionFunction_pos_iff.json) · [Theorem 6.12 · Reachable endpoints and positivity of the partition function](../results/DirectedPolymer.pointToPointPartitionFunction_pos_iff.md)

## Using the theorem

```lean
import DirectedPolymer.LocalizationAndBridges
#check DirectedPolymer.pointToPointPartitionFunction_pos_iff
```

One import loads the prerequisites. Keep fixed positive weights and ordered times. For each path probability use the positive finite normalizer for that terminal condition. Conditioning requires a positive-probability event.

The point-to-point partition function is positive exactly for endpoints reachable along a path of positive reference probability.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Which sites are reachable?” uses “Partition function with a fixed endpoint”.

“Partition function with a fixed endpoint” uses “Unnormalized mass of a path”.

## All indexed dependencies (7)

### Named in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Through terms in the type

- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 6.3 · Polymer bridge by conditioning on the endpoint](../results/DirectedPolymer.polymerMeasure_filter_endpoint_eq_pointToPointPolymerMeasure.md) · theorem · `DirectedPolymer.polymerMeasure_filter_endpoint_eq_pointToPointPolymerMeasure` · [map](DirectedPolymer.polymerMeasure_filter_endpoint_eq_pointToPointPolymerMeasure.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
