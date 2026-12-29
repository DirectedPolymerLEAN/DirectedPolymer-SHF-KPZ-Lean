# Definition 19.17 · Supremum of the normalized point-to-point partition function over times and endpoints — dependency map

[Interactive map](DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum.html) · [Dependency data](DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum.json) · [Definition 19.17 · Supremum of the normalized point-to-point partition function over times and endpoints](../results/DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum.md)

## Using the definition

```lean
import DirectedPolymer.Frozen.StrongDisorderGap.A1
#check DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum
```

One import loads the prerequisites. The environment is fixed. Specify the step law, the disorder law, an admissible parameter, a start and a finite cutoff.

For a fixed start at time m and site x, take the supremum of the normalized point-to-point partition function over all destinations and durations from 0 through L. The endpoint can vary with the duration.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Supremum of the normalized point-to-point partition function over times and endpoints” uses “Normalized partition function with a fixed endpoint”.

“Normalized partition function with a fixed endpoint” uses “Exponential weights in a fixed environment”.

“Normalized partition function with a fixed endpoint” uses “Partition function with a fixed endpoint”.

## All indexed dependencies (9)

### Named in the type

- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Additional ingredients in the construction

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.14 · Gibbs weight at a single site](../results/DirectedPolymer.gibbsFactor.md) · definition · `DirectedPolymer.gibbsFactor` · [map](DirectedPolymer.gibbsFactor.md)
- [Definition 1.55 · Normalized partition function with a fixed endpoint](../results/DirectedPolymer.normalizedPointToPointPartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPointPartitionFunction` · [map](DirectedPolymer.normalizedPointToPointPartitionFunction.md)
- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

## Used by (15)

### Changes of measure and negative free energy

- [Theorem 19.27 · Lower bounds for the tail of the point-to-point supremum at arbitrarily high levels](../results/DirectedPolymer.arbitrarily_large_endpoint_exceedances_of_strongDisorder.md) · theorem · `DirectedPolymer.arbitrarily_large_endpoint_exceedances_of_strongDisorder` · [map](DirectedPolymer.arbitrarily_large_endpoint_exceedances_of_strongDisorder.md)
- [Theorem 19.24 · Uniform comparison of expected point-to-plane and point-to-point suprema](../results/DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison_uniform.md) · theorem · `DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison_uniform` · [map](DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison_uniform.md)
- [Theorem 19.25 · Comparison of expected partition function suprema for a fixed walk](../results/DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison.md) · theorem · `DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison` · [map](DirectedPolymer.expected_normalizedPartitionFunctionSuprema_comparison.md)
- [Theorem 19.18 · Almost everywhere measurability and mean bounds for suprema of normalized partition functions](../results/DirectedPolymer.normalizedPartitionFunctionSuprema_first_moment_bounds.md) · theorem · `DirectedPolymer.normalizedPartitionFunctionSuprema_first_moment_bounds` · [map](DirectedPolymer.normalizedPartitionFunctionSuprema_first_moment_bounds.md)
- [Theorem 19.32 · Weak disorder at the critical inverse temperature for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature.md) · theorem · `DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature` · [map](DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature.md)
- [Theorem 19.21 · Short-block tail bounds from large values of point-to-point partition functions](../results/DirectedPolymer.logarithmic_short_block_tail_of_arbitrarily_large_endpoint_exceedances.md) · theorem · `DirectedPolymer.logarithmic_short_block_tail_of_arbitrarily_large_endpoint_exceedances` · [map](DirectedPolymer.logarithmic_short_block_tail_of_arbitrarily_large_endpoint_exceedances.md)
- [Theorem 19.26 · Infinite expectation of the supremum of normalized point-to-point partition functions](../results/DirectedPolymer.expected_normalizedPointToPointPartitionFunctionSupremum_eq_top.md) · theorem · `DirectedPolymer.expected_normalizedPointToPointPartitionFunctionSupremum_eq_top` · [map](DirectedPolymer.expected_normalizedPointToPointPartitionFunctionSupremum_eq_top.md)
- [Theorem 19.20 · Iteration of the restart bound for normalized point-to-point partition functions](../results/DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum_restart_pow.md) · theorem · `DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum_restart_pow` · [map](DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum_restart_pow.md)
- [Theorem 19.2 · For β ≥ 0, normalized free energy is negative exactly above the weak-disorder threshold](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt` · [map](DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md)
- [Theorem 19.29 · Negative normalized free energy in strong disorder when σ(β)² G > 1](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_strongDisorder_of_one_lt_variance_mul_green.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_neg_of_strongDisorder_of_one_lt_variance_mul_green` · [map](DirectedPolymer.normalizedFreeEnergy_neg_of_strongDisorder_of_one_lt_variance_mul_green.md)
- [Theorem 19.19 · Restarting when a normalized point-to-point partition function exceeds a threshold](../results/DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum_restart.md) · theorem · `DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum_restart` · [map](DirectedPolymer.normalizedPointToPointPartitionFunctionSupremum_restart.md)
- [Theorem 19.28 · Short-block tails in strong disorder](../results/DirectedPolymer.logarithmic_short_block_tail_of_strongDisorder.md) · theorem · `DirectedPolymer.logarithmic_short_block_tail_of_strongDisorder` · [map](DirectedPolymer.logarithmic_short_block_tail_of_strongDisorder.md)
- [Theorem 19.30 · Equivalence of strong and very strong disorder above the second-moment threshold](../results/DirectedPolymer.strongDisorder_iff_normalizedFreeEnergy_neg_of_l2CriticalInverseTemperature_lt.md) · theorem · `DirectedPolymer.strongDisorder_iff_normalizedFreeEnergy_neg_of_l2CriticalInverseTemperature_lt` · [map](DirectedPolymer.strongDisorder_iff_normalizedFreeEnergy_neg_of_l2CriticalInverseTemperature_lt.md)
- [Theorem 19.3 · Strong and very strong disorder for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md) · theorem · `DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg` · [map](DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md)
- [Theorem 19.31 · Weak disorder at criticality above the second-moment threshold](../results/DirectedPolymer.weakDisorder_at_criticalInverseTemperature_of_l2CriticalInverseTemperature_lt.md) · theorem · `DirectedPolymer.weakDisorder_at_criticalInverseTemperature_of_l2CriticalInverseTemperature_lt` · [map](DirectedPolymer.weakDisorder_at_criticalInverseTemperature_of_l2CriticalInverseTemperature_lt.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
