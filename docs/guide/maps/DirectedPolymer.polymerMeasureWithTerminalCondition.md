# Definition 1.23 · Polymer law with a terminal condition — dependency map

[Interactive map](DirectedPolymer.polymerMeasureWithTerminalCondition.html) · [Dependency data](DirectedPolymer.polymerMeasureWithTerminalCondition.json) · [Definition 1.23 · Polymer law with a terminal condition](../results/DirectedPolymer.polymerMeasureWithTerminalCondition.md)

## Using the definition

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.polymerMeasureWithTerminalCondition
```

One import loads the prerequisites. Select a free or fixed endpoint. For probabilities and reweighting assume the selected total mass is positive and finite and the site is at an arrival time.

Normalize the weights for the chosen endpoint condition. The selected partition function must be positive and finite. For a bridge this imposes no extra finiteness assumption on the free endpoint sum.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“The polymer law under a terminal condition” uses “Choosing a terminal condition”.

“The polymer law under a terminal condition” uses “The polymer law on paths”.

“The polymer law under a terminal condition” uses “Polymer bridge between two specified sites”.

“Choosing a terminal condition” uses “Partition function with a free endpoint”.

“The polymer law on paths” uses “Positivity with a free endpoint”.

“Polymer bridge between two specified sites” uses “Partition function with a fixed endpoint”.

## All indexed dependencies (13)

### Named in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.22 · Partition function with a terminal condition](../results/DirectedPolymer.partitionFunctionWithTerminalCondition.md) · definition · `DirectedPolymer.partitionFunctionWithTerminalCondition` · [map](DirectedPolymer.partitionFunctionWithTerminalCondition.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Through terms in the type

- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

### Additional ingredients in the construction

- [Definition 6.7 · Polymer bridge between two specified sites](../results/DirectedPolymer.pointToPointPolymerMeasure.md) · definition · `DirectedPolymer.pointToPointPolymerMeasure` · [map](DirectedPolymer.pointToPointPolymerMeasure.md)
- [Theorem 1.12 · Positivity of the point-to-plane partition function](../results/DirectedPolymer.pointToPlanePartitionFunction_pos.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_pos` · [map](DirectedPolymer.pointToPlanePartitionFunction_pos.md)
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum` · [map](DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)
- [Definition 1.13 · Polymer measure on paths](../results/DirectedPolymer.polymerMeasure.md) · definition · `DirectedPolymer.polymerMeasure` · [map](DirectedPolymer.polymerMeasure.md)

## Used by (13)

### Paths and partition functions

- [Theorem 1.25 · Effect of one site weight on a polymer expectation](../results/DirectedPolymer.polymerExpectation_mul_site_weight.md) · theorem · `DirectedPolymer.polymerExpectation_mul_site_weight` · [map](DirectedPolymer.polymerExpectation_mul_site_weight.md)
- [Theorem 1.24 · Effect of one site weight on the partition function](../results/DirectedPolymer.partitionFunction_mul_site_weight.md) · theorem · `DirectedPolymer.partitionFunction_mul_site_weight` · [map](DirectedPolymer.partitionFunction_mul_site_weight.md)
- [Theorem 1.38 · Composition of forward polymer transitions](../results/DirectedPolymer.forwardPolymerTransitionProbability_chapmanKolmogorov.md) · theorem · `DirectedPolymer.forwardPolymerTransitionProbability_chapmanKolmogorov` · [map](DirectedPolymer.forwardPolymerTransitionProbability_chapmanKolmogorov.md)
- [Theorem 1.28 · Single-site derivative of a polymer expectation](../results/DirectedPolymer.hasDerivAt_polymerExpectation_update_site.md) · theorem · `DirectedPolymer.hasDerivAt_polymerExpectation_update_site` · [map](DirectedPolymer.hasDerivAt_polymerExpectation_update_site.md)
- [Theorem 1.27 · Single-site derivative of the log partition function](../results/DirectedPolymer.hasDerivAt_log_partitionFunction_update_site.md) · theorem · `DirectedPolymer.hasDerivAt_log_partitionFunction_update_site` · [map](DirectedPolymer.hasDerivAt_log_partitionFunction_update_site.md)
- [Definition 1.31 · Forward polymer transition probabilities](../results/DirectedPolymer.forwardPolymerTransitionProbability.md) · definition · `DirectedPolymer.forwardPolymerTransitionProbability` · [map](DirectedPolymer.forwardPolymerTransitionProbability.md)
- [Theorem 1.35 · Forward transitions from partition functions](../results/DirectedPolymer.forwardPolymerTransitionProbability_eq_partition_function_ratio.md) · theorem · `DirectedPolymer.forwardPolymerTransitionProbability_eq_partition_function_ratio` · [map](DirectedPolymer.forwardPolymerTransitionProbability_eq_partition_function_ratio.md)
- [Theorem 1.36 · One-step forward polymer transition](../results/DirectedPolymer.forwardPolymerTransitionProbability_one_step.md) · theorem · `DirectedPolymer.forwardPolymerTransitionProbability_one_step` · [map](DirectedPolymer.forwardPolymerTransitionProbability_one_step.md)
- [Theorem 1.26 · Visit probability after changing the disorder at one site](../results/DirectedPolymer.polymerVisitProbability_update_site_from_zero.md) · theorem · `DirectedPolymer.polymerVisitProbability_update_site_from_zero` · [map](DirectedPolymer.polymerVisitProbability_update_site_from_zero.md)
- [Theorem 1.30 · Squared derivatives of the log partition function and expected interval overlap](../results/DirectedPolymer.sum_sq_deriv_log_pointToPlane_eq_expectedIntervalOverlap.md) · theorem · `DirectedPolymer.sum_sq_deriv_log_pointToPlane_eq_expectedIntervalOverlap` · [map](DirectedPolymer.sum_sq_deriv_log_pointToPlane_eq_expectedIntervalOverlap.md)
- [Theorem 1.29 · Squared derivatives of the log partition function and visit probabilities](../results/DirectedPolymer.sum_sq_deriv_log_partitionFunction_eq_sum_sq_visit.md) · theorem · `DirectedPolymer.sum_sq_deriv_log_partitionFunction_eq_sum_sq_visit` · [map](DirectedPolymer.sum_sq_deriv_log_partitionFunction_eq_sum_sq_visit.md)
- [Theorem 1.33 · Forward Markov property of the polymer](../results/DirectedPolymer.polymerMeasure_future_given_past.md) · theorem · `DirectedPolymer.polymerMeasure_future_given_past` · [map](DirectedPolymer.polymerMeasure_future_given_past.md)
- [Theorem 1.34 · Backward Markov property of the polymer](../results/DirectedPolymer.polymerMeasure_past_given_future.md) · theorem · `DirectedPolymer.polymerMeasure_past_given_future` · [map](DirectedPolymer.polymerMeasure_past_given_future.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
