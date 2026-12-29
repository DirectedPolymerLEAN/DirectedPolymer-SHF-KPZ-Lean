# Theorem 6.10 · Conditional overlap bound for a fixed path — dependency map

[Interactive map](DirectedPolymer.conditionalOverlap_sq_le_expectedIntervalOverlap.html) · [Dependency data](DirectedPolymer.conditionalOverlap_sq_le_expectedIntervalOverlap.json) · [Theorem 6.10 · Conditional overlap bound for a fixed path](../results/DirectedPolymer.conditionalOverlap_sq_le_expectedIntervalOverlap.md)

## Using the theorem

```lean
import DirectedPolymer.LocalizationAndBridges
#check DirectedPolymer.conditionalOverlap_sq_le_expectedIntervalOverlap
```

One import loads the prerequisites. Take positive site weights and a finite free partition function from (m,x) to time N. Choose m ≤ a ≤ b ≤ N. Both endpoints of the observation interval count.

Take positive site weights and a finite free partition function from (m,x) to time N. Choose m ≤ a ≤ b ≤ N. Both endpoints of the observation interval count. The squared conditional overlap of each path is bounded by the expected overlap on the interval.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“A bound for overlap with any fixed path” uses “Overlap with a fixed path”.

“A bound for overlap with any fixed path” uses “Expected overlap on a time interval”.

“Overlap with a fixed path” uses “Visiting a site at a specified time”.

“Expected overlap on a time interval” uses “Visiting a site at a specified time”.

## All indexed dependencies (14)

### Named in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 5.13 · Expected overlap on a time interval](../results/DirectedPolymer.expectedIntervalOverlap.md) · definition · `DirectedPolymer.expectedIntervalOverlap` · [map](DirectedPolymer.expectedIntervalOverlap.md)
- [Definition 5.12 · Overlap with a fixed path](../results/DirectedPolymer.conditionalOverlap.md) · definition · `DirectedPolymer.conditionalOverlap` · [map](DirectedPolymer.conditionalOverlap.md)
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Through terms in the type

- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Theorem 1.12 · Positivity of the point-to-plane partition function](../results/DirectedPolymer.pointToPlanePartitionFunction_pos.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_pos` · [map](DirectedPolymer.pointToPlanePartitionFunction_pos.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum` · [map](DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)
- [Definition 1.13 · Polymer measure on paths](../results/DirectedPolymer.polymerMeasure.md) · definition · `DirectedPolymer.polymerMeasure` · [map](DirectedPolymer.polymerMeasure.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)
- [Definition 5.11 · Polymer visit probability](../results/DirectedPolymer.polymerVisitProbability.md) · definition · `DirectedPolymer.polymerVisitProbability` · [map](DirectedPolymer.polymerVisitProbability.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 6.11 · Expected interval overlap via maximal conditional overlap](../results/DirectedPolymer.expectedIntervalOverlap_bounds_by_iSup_conditionalOverlap.md) · theorem · `DirectedPolymer.expectedIntervalOverlap_bounds_by_iSup_conditionalOverlap` · [map](DirectedPolymer.expectedIntervalOverlap_bounds_by_iSup_conditionalOverlap.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
