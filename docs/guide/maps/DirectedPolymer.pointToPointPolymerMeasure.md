# Definition 6.7 · Polymer bridge between two specified sites — dependency map

[Interactive map](DirectedPolymer.pointToPointPolymerMeasure.html) · [Dependency data](DirectedPolymer.pointToPointPolymerMeasure.json) · [Definition 6.7 · Polymer bridge between two specified sites](../results/DirectedPolymer.pointToPointPolymerMeasure.md)

## Using the definition

```lean
import DirectedPolymer.LocalizationAndBridges
#check DirectedPolymer.pointToPointPolymerMeasure
```

One import loads the prerequisites. Fix positive site weights, times m ≤ n and two sites. Assume the point-to-point mass between the specified endpoints is positive and finite.

The point-to-point polymer measure normalizes path weights for paths ending at a specified site. The restricted mass must be positive and finite. The unrestricted mass can be infinite.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Polymer bridge between two specified sites” uses “Partition function with a fixed endpoint”.

“Partition function with a fixed endpoint” uses “Unnormalized mass of a path”.

## All indexed dependencies (7)

### Named in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Through terms in the type

- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

## Used by (23)

### Paths and partition functions

- [Definition 1.32 · Backward polymer transition probabilities](../results/DirectedPolymer.backwardPolymerTransitionProbability.md) · definition · `DirectedPolymer.backwardPolymerTransitionProbability` · [map](DirectedPolymer.backwardPolymerTransitionProbability.md)
- [Theorem 1.25 · Effect of one site weight on a polymer expectation](../results/DirectedPolymer.polymerExpectation_mul_site_weight.md) · theorem · `DirectedPolymer.polymerExpectation_mul_site_weight` · [map](DirectedPolymer.polymerExpectation_mul_site_weight.md)
- [Theorem 1.24 · Effect of one site weight on the partition function](../results/DirectedPolymer.partitionFunction_mul_site_weight.md) · theorem · `DirectedPolymer.partitionFunction_mul_site_weight` · [map](DirectedPolymer.partitionFunction_mul_site_weight.md)
- [Theorem 1.39 · Composition of backward polymer transitions](../results/DirectedPolymer.backwardPolymerTransitionProbability_chapmanKolmogorov.md) · theorem · `DirectedPolymer.backwardPolymerTransitionProbability_chapmanKolmogorov` · [map](DirectedPolymer.backwardPolymerTransitionProbability_chapmanKolmogorov.md)
- [Theorem 1.38 · Composition of forward polymer transitions](../results/DirectedPolymer.forwardPolymerTransitionProbability_chapmanKolmogorov.md) · theorem · `DirectedPolymer.forwardPolymerTransitionProbability_chapmanKolmogorov` · [map](DirectedPolymer.forwardPolymerTransitionProbability_chapmanKolmogorov.md)
- [Theorem 1.28 · Single-site derivative of a polymer expectation](../results/DirectedPolymer.hasDerivAt_polymerExpectation_update_site.md) · theorem · `DirectedPolymer.hasDerivAt_polymerExpectation_update_site` · [map](DirectedPolymer.hasDerivAt_polymerExpectation_update_site.md)
- [Theorem 1.27 · Single-site derivative of the log partition function](../results/DirectedPolymer.hasDerivAt_log_partitionFunction_update_site.md) · theorem · `DirectedPolymer.hasDerivAt_log_partitionFunction_update_site` · [map](DirectedPolymer.hasDerivAt_log_partitionFunction_update_site.md)
- [Definition 1.31 · Forward polymer transition probabilities](../results/DirectedPolymer.forwardPolymerTransitionProbability.md) · definition · `DirectedPolymer.forwardPolymerTransitionProbability` · [map](DirectedPolymer.forwardPolymerTransitionProbability.md)
- [Theorem 1.35 · Forward transitions from partition functions](../results/DirectedPolymer.forwardPolymerTransitionProbability_eq_partition_function_ratio.md) · theorem · `DirectedPolymer.forwardPolymerTransitionProbability_eq_partition_function_ratio` · [map](DirectedPolymer.forwardPolymerTransitionProbability_eq_partition_function_ratio.md)
- [Theorem 1.37 · One-step backward polymer transition](../results/DirectedPolymer.backwardPolymerTransitionProbability_one_step.md) · theorem · `DirectedPolymer.backwardPolymerTransitionProbability_one_step` · [map](DirectedPolymer.backwardPolymerTransitionProbability_one_step.md)
- [Theorem 1.36 · One-step forward polymer transition](../results/DirectedPolymer.forwardPolymerTransitionProbability_one_step.md) · theorem · `DirectedPolymer.forwardPolymerTransitionProbability_one_step` · [map](DirectedPolymer.forwardPolymerTransitionProbability_one_step.md)
- [Theorem 1.26 · Visit probability after changing the disorder at one site](../results/DirectedPolymer.polymerVisitProbability_update_site_from_zero.md) · theorem · `DirectedPolymer.polymerVisitProbability_update_site_from_zero` · [map](DirectedPolymer.polymerVisitProbability_update_site_from_zero.md)
- [Theorem 1.30 · Squared derivatives of the log partition function and expected interval overlap](../results/DirectedPolymer.sum_sq_deriv_log_pointToPlane_eq_expectedIntervalOverlap.md) · theorem · `DirectedPolymer.sum_sq_deriv_log_pointToPlane_eq_expectedIntervalOverlap` · [map](DirectedPolymer.sum_sq_deriv_log_pointToPlane_eq_expectedIntervalOverlap.md)
- [Theorem 1.29 · Squared derivatives of the log partition function and visit probabilities](../results/DirectedPolymer.sum_sq_deriv_log_partitionFunction_eq_sum_sq_visit.md) · theorem · `DirectedPolymer.sum_sq_deriv_log_partitionFunction_eq_sum_sq_visit` · [map](DirectedPolymer.sum_sq_deriv_log_partitionFunction_eq_sum_sq_visit.md)
- [Theorem 1.33 · Forward Markov property of the polymer](../results/DirectedPolymer.polymerMeasure_future_given_past.md) · theorem · `DirectedPolymer.polymerMeasure_future_given_past` · [map](DirectedPolymer.polymerMeasure_future_given_past.md)
- [Theorem 1.34 · Backward Markov property of the polymer](../results/DirectedPolymer.polymerMeasure_past_given_future.md) · theorem · `DirectedPolymer.polymerMeasure_past_given_future` · [map](DirectedPolymer.polymerMeasure_past_given_future.md)
- [Definition 1.23 · Polymer law with a terminal condition](../results/DirectedPolymer.polymerMeasureWithTerminalCondition.md) · definition · `DirectedPolymer.polymerMeasureWithTerminalCondition` · [map](DirectedPolymer.polymerMeasureWithTerminalCondition.md)

### Visits and overlap

- [Theorem 6.3 · Polymer bridge by conditioning on the endpoint](../results/DirectedPolymer.polymerMeasure_filter_endpoint_eq_pointToPointPolymerMeasure.md) · theorem · `DirectedPolymer.polymerMeasure_filter_endpoint_eq_pointToPointPolymerMeasure` · [map](DirectedPolymer.polymerMeasure_filter_endpoint_eq_pointToPointPolymerMeasure.md)
- [Theorem 6.13 · Probability of a path under a polymer bridge](../results/DirectedPolymer.pointToPointPolymerMeasure_apply.md) · theorem · `DirectedPolymer.pointToPointPolymerMeasure_apply` · [map](DirectedPolymer.pointToPointPolymerMeasure_apply.md)
- [Theorem 6.18 · Bridge law of a segment given the exterior](../results/DirectedPolymer.pathSegmentIncrements_given_exterior.md) · theorem · `DirectedPolymer.pathSegmentIncrements_given_exterior` · [map](DirectedPolymer.pathSegmentIncrements_given_exterior.md)
- [Theorem 6.14 · One-time marginal of a polymer bridge](../results/DirectedPolymer.pointToPointPolymerMeasure_position.md) · theorem · `DirectedPolymer.pointToPointPolymerMeasure_position` · [map](DirectedPolymer.pointToPointPolymerMeasure_position.md)
- [Theorem 6.17 · Conditional independence of three bridge segments](../results/DirectedPolymer.pointToPointPolymerMeasure_filter_two_positions.md) · theorem · `DirectedPolymer.pointToPointPolymerMeasure_filter_two_positions` · [map](DirectedPolymer.pointToPointPolymerMeasure_filter_two_positions.md)
- [Theorem 6.16 · Conditional independence of three polymer segments](../results/DirectedPolymer.polymerMeasure_filter_two_positions.md) · theorem · `DirectedPolymer.polymerMeasure_filter_two_positions` · [map](DirectedPolymer.polymerMeasure_filter_two_positions.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
