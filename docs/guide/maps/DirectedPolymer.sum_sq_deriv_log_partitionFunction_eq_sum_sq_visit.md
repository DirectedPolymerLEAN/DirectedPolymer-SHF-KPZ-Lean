# Theorem 1.29 · Squared derivatives of the log partition function and visit probabilities — dependency map

[Interactive map](DirectedPolymer.sum_sq_deriv_log_partitionFunction_eq_sum_sq_visit.html) · [Dependency data](DirectedPolymer.sum_sq_deriv_log_partitionFunction_eq_sum_sq_visit.json) · [Theorem 1.29 · Squared derivatives of the log partition function and visit probabilities](../results/DirectedPolymer.sum_sq_deriv_log_partitionFunction_eq_sum_sq_visit.md)

## Using the theorem

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.sum_sq_deriv_log_partitionFunction_eq_sum_sq_visit
```

One import loads the prerequisites. Use Gibbs weights and a positive finite partition function under the selected terminal condition. When a coordinate varies all other coordinates and the observable stay fixed.

Take all sites and a nonempty interval of arrival times. At each time the sum over sites of the squared derivatives of the log partition function converges. Summing over the interval gives β² times the expected number of meetings there of two independent paths from the same polymer measure, with the same endpoint condition.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Squared derivatives of the log partition function and visit probabilities” uses “The polymer law under a terminal condition”.

“Squared derivatives of the log partition function and visit probabilities” uses “Exponential weights in a fixed environment”.

“Squared derivatives of the log partition function and visit probabilities” shares an internal proof step with “Differentiating the log partition function at one site”. The public counterpart is outside the dependency count.

“The polymer law under a terminal condition” uses “Choosing a terminal condition”.

“Exponential weights in a fixed environment” uses “Sites in the integer lattice”.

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

- [Theorem 1.27 · Single-site derivative of the log partition function](../results/DirectedPolymer.hasDerivAt_log_partitionFunction_update_site.md) · theorem · `DirectedPolymer.hasDerivAt_log_partitionFunction_update_site` · [map](DirectedPolymer.hasDerivAt_log_partitionFunction_update_site.md)
- [Theorem 1.30 · Squared derivatives of the log partition function and expected interval overlap](../results/DirectedPolymer.sum_sq_deriv_log_pointToPlane_eq_expectedIntervalOverlap.md) · theorem · `DirectedPolymer.sum_sq_deriv_log_pointToPlane_eq_expectedIntervalOverlap` · [map](DirectedPolymer.sum_sq_deriv_log_pointToPlane_eq_expectedIntervalOverlap.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
