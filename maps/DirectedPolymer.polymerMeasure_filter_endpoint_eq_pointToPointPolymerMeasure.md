# Theorem 6.3 · Polymer bridge by conditioning on the endpoint — dependency map

[Interactive map](DirectedPolymer.polymerMeasure_filter_endpoint_eq_pointToPointPolymerMeasure.html) · [Dependency data](DirectedPolymer.polymerMeasure_filter_endpoint_eq_pointToPointPolymerMeasure.json) · [Theorem 6.3 · Polymer bridge by conditioning on the endpoint](../results/DirectedPolymer.polymerMeasure_filter_endpoint_eq_pointToPointPolymerMeasure.md)

## Using the theorem

```lean
import DirectedPolymer.LocalizationAndBridges
#check DirectedPolymer.polymerMeasure_filter_endpoint_eq_pointToPointPolymerMeasure
```

One import loads the prerequisites. Keep fixed positive weights and ordered times. For each path probability use the positive finite normalizer for that terminal condition. Conditioning requires a positive-probability event.

Conditioning the point-to-plane law on a reachable endpoint gives the bridge. Assume a finite partition function with free endpoint and positive mass at the prescribed endpoint.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Conditioning on the terminal site” uses “Polymer bridge between two specified sites”.

“Conditioning on the terminal site” uses “The polymer law on paths”.

“Conditioning on the terminal site” shares an internal proof step with “Which sites are reachable?”. The public counterpart is outside the dependency count.

“Polymer bridge between two specified sites” uses “Partition function with a fixed endpoint”.

“The polymer law on paths” uses “Positivity with a free endpoint”.

## All indexed dependencies (12)

### Named in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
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

## Common internal steps outside the counts

- [Theorem 6.12 · Reachable endpoints and positivity of the partition function](../results/DirectedPolymer.pointToPointPartitionFunction_pos_iff.md) · theorem · `DirectedPolymer.pointToPointPartitionFunction_pos_iff` · [map](DirectedPolymer.pointToPointPartitionFunction_pos_iff.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
