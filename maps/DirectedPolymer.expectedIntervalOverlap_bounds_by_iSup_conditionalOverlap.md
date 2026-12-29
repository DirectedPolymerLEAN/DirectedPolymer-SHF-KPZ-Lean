# Theorem 6.11 · Expected interval overlap via maximal conditional overlap — dependency map

[Interactive map](DirectedPolymer.expectedIntervalOverlap_bounds_by_iSup_conditionalOverlap.html) · [Dependency data](DirectedPolymer.expectedIntervalOverlap_bounds_by_iSup_conditionalOverlap.json) · [Theorem 6.11 · Expected interval overlap via maximal conditional overlap](../results/DirectedPolymer.expectedIntervalOverlap_bounds_by_iSup_conditionalOverlap.md)

## Using the theorem

```lean
import DirectedPolymer.LocalizationAndBridges
#check DirectedPolymer.expectedIntervalOverlap_bounds_by_iSup_conditionalOverlap
```

One import loads the prerequisites. Take positive site weights and a finite free partition function from (m,x) to time N. Choose m ≤ a ≤ b ≤ N. Both endpoints of the observation interval count.

Let M be the supremum of conditional overlaps over paths of positive polymer probability. With the interval and environment fixed, the expected interval overlap lies between M² and M.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Bounds using the best overlap on the support” shares an internal proof step with “A bound for overlap with any fixed path”. The public counterpart is outside the dependency count.

“Bounds using the best overlap on the support” shares an internal proof step with “A path attaining at least the average overlap”. The public counterpart is outside the dependency count.

“Bounds using the best overlap on the support” uses “Averaging the conditional overlap”.

The internal step shared with “A bound for overlap with any fixed path” uses “Overlap with a fixed path”.

“Averaging the conditional overlap” uses “Expected overlap on a time interval”.

## All indexed dependencies (15)

### Named in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 5.13 · Expected overlap on a time interval](../results/DirectedPolymer.expectedIntervalOverlap.md) · definition · `DirectedPolymer.expectedIntervalOverlap` · [map](DirectedPolymer.expectedIntervalOverlap.md)
- [Definition 5.12 · Overlap with a fixed path](../results/DirectedPolymer.conditionalOverlap.md) · definition · `DirectedPolymer.conditionalOverlap` · [map](DirectedPolymer.conditionalOverlap.md)
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 1.13 · Polymer measure on paths](../results/DirectedPolymer.polymerMeasure.md) · definition · `DirectedPolymer.polymerMeasure` · [map](DirectedPolymer.polymerMeasure.md)

### Through terms in the type

- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Theorem 1.12 · Positivity of the point-to-plane partition function](../results/DirectedPolymer.pointToPlanePartitionFunction_pos.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_pos` · [map](DirectedPolymer.pointToPlanePartitionFunction_pos.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum` · [map](DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)
- [Definition 5.11 · Polymer visit probability](../results/DirectedPolymer.polymerVisitProbability.md) · definition · `DirectedPolymer.polymerVisitProbability` · [map](DirectedPolymer.polymerVisitProbability.md)

### Additional ingredients in the proof

- [Theorem 5.18 · Averaging the conditional overlap](../results/DirectedPolymer.tsum_polymerMeasure_mul_conditionalOverlap_eq_expectedIntervalOverlap.md) · theorem · `DirectedPolymer.tsum_polymerMeasure_mul_conditionalOverlap_eq_expectedIntervalOverlap` · [map](DirectedPolymer.tsum_polymerMeasure_mul_conditionalOverlap_eq_expectedIntervalOverlap.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 6.10 · Conditional overlap bound for a fixed path](../results/DirectedPolymer.conditionalOverlap_sq_le_expectedIntervalOverlap.md) · theorem · `DirectedPolymer.conditionalOverlap_sq_le_expectedIntervalOverlap` · [map](DirectedPolymer.conditionalOverlap_sq_le_expectedIntervalOverlap.md)
- [Theorem 6.2 · Existence of a path with at least average overlap](../results/DirectedPolymer.exists_mem_support_expectedIntervalOverlap_le_conditionalOverlap.md) · theorem · `DirectedPolymer.exists_mem_support_expectedIntervalOverlap_le_conditionalOverlap` · [map](DirectedPolymer.exists_mem_support_expectedIntervalOverlap_le_conditionalOverlap.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
