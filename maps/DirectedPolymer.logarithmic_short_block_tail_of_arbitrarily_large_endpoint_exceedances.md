# Theorem 19.21 · Short-block tail bounds from large values of point-to-point partition functions — dependency map

[Interactive map](DirectedPolymer.logarithmic_short_block_tail_of_arbitrarily_large_endpoint_exceedances.html) · [Dependency data](DirectedPolymer.logarithmic_short_block_tail_of_arbitrarily_large_endpoint_exceedances.json) · [Theorem 19.21 · Short-block tail bounds from large values of point-to-point partition functions](../results/DirectedPolymer.logarithmic_short_block_tail_of_arbitrarily_large_endpoint_exceedances.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.A4
#check DirectedPolymer.logarithmic_short_block_tail_of_arbitrarily_large_endpoint_exceedances
```

One import loads the prerequisites. Use the given walk law, an independent environment of common law ν and an admissible β. Fix the starting site unless the bound explicitly ranges over starts.

Suppose that from one fixed start, for each ε > 0 there are arbitrarily large u for which the point-to-point supremum over all durations strictly exceeds u with probability at least u^(−1−ε). Then for every ε > 0 and every sufficiently large u, at some positive duration at most C log u, the normalized point-to-plane partition function from time zero and the origin strictly exceeds u with probability at least u^(−1−ε). The constant and the lower cutoff for u may depend on ε.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Short-block tail bounds from large values of point-to-point partition functions” shares an internal proof step with “Iteration of the restart bound for normalized point-to-point partition functions”. The public counterpart is outside the dependency count.

“Short-block tail bounds from large values of point-to-point partition functions” uses “The logarithmic short-block tail assumption”.

“Short-block tail bounds from large values of point-to-point partition functions” uses “Supremum of the normalized point-to-point partition function over times and endpoints”.

The internal step shared with “Iteration of the restart bound for normalized point-to-point partition functions” uses “Cutting a path between two prescribed endpoints”.

## All indexed dependencies (21)

### Named in the type

- [Definition 19.17 · Supremum of the normalized point-to-point partition function over times and endpoints](../results/DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum.md) · definition · `DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum` · [map](DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 7.14 · Logarithmic short-block tail condition](../results/DirectedPolymer.HasLogarithmicShortBlockTail.md) · definition · `DirectedPolymer.HasLogarithmicShortBlockTail` · [map](DirectedPolymer.HasLogarithmicShortBlockTail.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.14 · Gibbs weight at a single site](../results/DirectedPolymer.gibbsFactor.md) · definition · `DirectedPolymer.gibbsFactor` · [map](DirectedPolymer.gibbsFactor.md)
- [Definition 1.55 · Normalized partition function with a fixed endpoint](../results/DirectedPolymer.normalizedPointToPointPartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPointPartitionFunction` · [map](DirectedPolymer.normalizedPointToPointPartitionFunction.md)
- [Definition 1.3 · Normalized partition function with a free endpoint](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction.md)
- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

### Additional ingredients in the proof

- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)
- [Theorem 1.19 · Point-to-plane partition function at zero duration](../results/DirectedPolymer.pointToPlanePartitionFunction_zero_duration.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_zero_duration` · [map](DirectedPolymer.pointToPlanePartitionFunction_zero_duration.md)
- [Theorem 1.20 · Concatenation with fixed endpoints](../results/DirectedPolymer.pointToPointPartitionFunction_concatenation.md) · theorem · `DirectedPolymer.pointToPointPartitionFunction_concatenation` · [map](DirectedPolymer.pointToPointPartitionFunction_concatenation.md)
- [Definition 1.57 · Disorder filtration](../results/DirectedPolymer.disorderFiltration.md) · definition · `DirectedPolymer.disorderFiltration` · [map](DirectedPolymer.disorderFiltration.md)
- [Definition 1.54 · Field of normalized site weights](../results/DirectedPolymer.normalizedGibbsFactor.md) · definition · `DirectedPolymer.normalizedGibbsFactor` · [map](DirectedPolymer.normalizedGibbsFactor.md)
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Definition 3.12 · Space and time shifts of the environment](../results/DirectedPolymer.environmentShift.md) · definition · `DirectedPolymer.environmentShift` · [map](DirectedPolymer.environmentShift.md)
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum` · [map](DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)
- [Theorem 3.16 · Translation of normalized partition functions](../results/DirectedPolymer.normalizedPartitionFunctions_environmentShift.md) · theorem · `DirectedPolymer.normalizedPartitionFunctions_environmentShift` · [map](DirectedPolymer.normalizedPartitionFunctions_environmentShift.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 19.28 · Short-block tails in strong disorder](../results/DirectedPolymer.logarithmic_short_block_tail_of_strongDisorder.md) · theorem · `DirectedPolymer.logarithmic_short_block_tail_of_strongDisorder` · [map](DirectedPolymer.logarithmic_short_block_tail_of_strongDisorder.md)
- [Theorem 19.20 · Iteration of the restart bound for normalized point-to-point partition functions](../results/DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum_restart_pow.md) · theorem · `DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum_restart_pow` · [map](DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum_restart_pow.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
