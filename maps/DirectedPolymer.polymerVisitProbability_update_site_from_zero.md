# Theorem 1.26 · Visit probability after changing the disorder at one site — dependency map

[Interactive map](DirectedPolymer.polymerVisitProbability_update_site_from_zero.html) · [Dependency data](DirectedPolymer.polymerVisitProbability_update_site_from_zero.json) · [Theorem 1.26 · Visit probability after changing the disorder at one site](../results/DirectedPolymer.polymerVisitProbability_update_site_from_zero.md)

## Using the theorem

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.polymerVisitProbability_update_site_from_zero
```

One import loads the prerequisites. Use Gibbs weights and a positive finite partition function under the selected terminal condition. When a coordinate varies all other coordinates and the observable stay fixed.

First set the disorder at (k,y) to zero and call the resulting visit probability α. Replacing that value by r gives the probability α exp(βr) divided by 1 − α + α exp(βr). Here r is the disorder value itself. The new Gibbs weight at that site is exp(βr).

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Recovering a visit probability from the value at zero” shares an internal proof step with “Changing one weight in a polymer expectation”. The public counterpart is outside the dependency count.

“Recovering a visit probability from the value at zero” shares an internal proof step with “Changing one weight in the partition function”. The public counterpart is outside the dependency count.

“Recovering a visit probability from the value at zero” uses “The polymer law under a terminal condition”.

“The polymer law under a terminal condition” uses “Choosing a terminal condition”.

## All indexed dependencies (15)

### Named in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.22 · Partition function with a terminal condition](../results/DirectedPolymer.partitionFunctionWithTerminalCondition.md) · definition · `DirectedPolymer.partitionFunctionWithTerminalCondition` · [map](DirectedPolymer.partitionFunctionWithTerminalCondition.md)
- [Definition 1.14 · Gibbs weight at a single site](../results/DirectedPolymer.gibbsFactor.md) · definition · `DirectedPolymer.gibbsFactor` · [map](DirectedPolymer.gibbsFactor.md)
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

## Common internal steps outside the counts

- [Theorem 1.24 · Effect of one site weight on the partition function](../results/DirectedPolymer.partitionFunction_mul_site_weight.md) · theorem · `DirectedPolymer.partitionFunction_mul_site_weight` · [map](DirectedPolymer.partitionFunction_mul_site_weight.md)
- [Theorem 1.25 · Effect of one site weight on a polymer expectation](../results/DirectedPolymer.polymerExpectation_mul_site_weight.md) · theorem · `DirectedPolymer.polymerExpectation_mul_site_weight` · [map](DirectedPolymer.polymerExpectation_mul_site_weight.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
