# Theorem 1.35 · Forward transitions from partition functions — dependency map

[Interactive map](DirectedPolymer.forwardPolymerTransitionProbability_eq_partition_function_ratio.html) · [Dependency data](DirectedPolymer.forwardPolymerTransitionProbability_eq_partition_function_ratio.json) · [Theorem 1.35 · Forward transitions from partition functions](../results/DirectedPolymer.forwardPolymerTransitionProbability_eq_partition_function_ratio.md)

## Using the theorem

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.forwardPolymerTransitionProbability_eq_partition_function_ratio
```

One import loads the prerequisites. Ordered times and positive weights. The relevant path or bridge law must have positive finite mass. Condition only on events of positive probability.

To reach y at time u from x at time s, multiply the partition function between the two points by the partition function from (u,y) to the terminal condition. Divide by the partition function from (s,x) to that condition. If s = u the first segment is empty. Zero mass contributes zero even when the continuation has infinite mass.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Forward transitions from partition functions” uses “Forward transitions”.

“Forward transitions” uses “The polymer law under a terminal condition”.

## All indexed dependencies (15)

### Named in the type

- [Definition 1.22 · Partition function with a terminal condition](../results/DirectedPolymer.partitionFunctionWithTerminalCondition.md) · definition · `DirectedPolymer.partitionFunctionWithTerminalCondition` · [map](DirectedPolymer.partitionFunctionWithTerminalCondition.md)
- [Definition 1.31 · Forward polymer transition probabilities](../results/DirectedPolymer.forwardPolymerTransitionProbability.md) · definition · `DirectedPolymer.forwardPolymerTransitionProbability` · [map](DirectedPolymer.forwardPolymerTransitionProbability.md)
- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Definition 6.7 · Polymer bridge between two specified sites](../results/DirectedPolymer.pointToPointPolymerMeasure.md) · definition · `DirectedPolymer.pointToPointPolymerMeasure` · [map](DirectedPolymer.pointToPointPolymerMeasure.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Theorem 1.12 · Positivity of the point-to-plane partition function](../results/DirectedPolymer.pointToPlanePartitionFunction_pos.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_pos` · [map](DirectedPolymer.pointToPlanePartitionFunction_pos.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum` · [map](DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)
- [Definition 1.13 · Polymer measure on paths](../results/DirectedPolymer.polymerMeasure.md) · definition · `DirectedPolymer.polymerMeasure` · [map](DirectedPolymer.polymerMeasure.md)
- [Definition 1.23 · Polymer law with a terminal condition](../results/DirectedPolymer.polymerMeasureWithTerminalCondition.md) · definition · `DirectedPolymer.polymerMeasureWithTerminalCondition` · [map](DirectedPolymer.polymerMeasureWithTerminalCondition.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 1.38 · Composition of forward polymer transitions](../results/DirectedPolymer.forwardPolymerTransitionProbability_chapmanKolmogorov.md) · theorem · `DirectedPolymer.forwardPolymerTransitionProbability_chapmanKolmogorov` · [map](DirectedPolymer.forwardPolymerTransitionProbability_chapmanKolmogorov.md)
- [Theorem 1.36 · One-step forward polymer transition](../results/DirectedPolymer.forwardPolymerTransitionProbability_one_step.md) · theorem · `DirectedPolymer.forwardPolymerTransitionProbability_one_step` · [map](DirectedPolymer.forwardPolymerTransitionProbability_one_step.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
