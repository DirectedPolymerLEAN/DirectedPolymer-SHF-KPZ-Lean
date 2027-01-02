# Definition 7.14 · Logarithmic short-block tail condition — dependency map

[Interactive map](DirectedPolymer.HasLogarithmicShortBlockTail.html) · [Dependency data](DirectedPolymer.HasLogarithmicShortBlockTail.json) · [Definition 7.14 · Logarithmic short-block tail condition](../results/DirectedPolymer.HasLogarithmicShortBlockTail.md)

## Using the definition

```lean
import DirectedPolymer.RandomEnvironment.HasLogarithmicShortBlockTail
#check DirectedPolymer.HasLogarithmicShortBlockTail
```

One import loads the prerequisites. Use normalized partition functions at an admissible parameter. The tail is a hypothesis on their probabilities. The square-root bound in 7.12 uses simple symmetric walk and independent disorder variables with common law ν.

For every ρ > 0 choose C > 0 and a threshold greater than one. For every level u at or above the threshold there is a deterministic positive integer s ≤ C log u for which the normalized partition function from the origin at time zero strictly exceeds u with probability at least u^(−1−ρ).

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“The logarithmic short-block tail assumption” uses “Normalized partition function with a free endpoint”.

“Normalized partition function with a free endpoint” uses “Normalized partition function with a fixed endpoint”.

## All indexed dependencies (10)

### Named in the type

- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Additional ingredients in the construction

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.14 · Gibbs weight at a single site](../results/DirectedPolymer.gibbsFactor.md) · definition · `DirectedPolymer.gibbsFactor` · [map](DirectedPolymer.gibbsFactor.md)
- [Definition 1.55 · Normalized partition function with a fixed endpoint](../results/DirectedPolymer.normalizedPointToPointPartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPointPartitionFunction` · [map](DirectedPolymer.normalizedPointToPointPartitionFunction.md)
- [Definition 1.3 · Normalized partition function with a free endpoint](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction.md)
- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

## Used by (11)

### Changes of measure and coarse graining

- [Theorem 7.12 · Square-root moment bound from a short-block tail](../results/DirectedPolymer.exists_small_sqrt_moment_simpleSymmetric_of_logarithmic_short_block_tail.md) · theorem · `DirectedPolymer.exists_small_sqrt_moment_simpleSymmetric_of_logarithmic_short_block_tail` · [map](DirectedPolymer.exists_small_sqrt_moment_simpleSymmetric_of_logarithmic_short_block_tail.md)

### Changes of measure and negative free energy

- [Theorem 19.15 · Short-block criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_logarithmic_short_block_tail.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_neg_of_logarithmic_short_block_tail` · [map](DirectedPolymer.normalizedFreeEnergy_neg_of_logarithmic_short_block_tail.md)
- [Theorem 19.32 · Weak disorder at the critical inverse temperature for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature.md) · theorem · `DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature` · [map](DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature.md)
- [Theorem 19.14 · Decay of fractional moments from a short-block tail bound](../results/DirectedPolymer.tendsto_mul_integral_rpow_of_logarithmic_short_block_tail.md) · theorem · `DirectedPolymer.tendsto_mul_integral_rpow_of_logarithmic_short_block_tail` · [map](DirectedPolymer.tendsto_mul_integral_rpow_of_logarithmic_short_block_tail.md)
- [Theorem 19.21 · Short-block tail bounds from large values of point-to-point partition functions](../results/DirectedPolymer.logarithmic_short_block_tail_of_arbitrarily_large_endpoint_exceedances.md) · theorem · `DirectedPolymer.logarithmic_short_block_tail_of_arbitrarily_large_endpoint_exceedances` · [map](DirectedPolymer.logarithmic_short_block_tail_of_arbitrarily_large_endpoint_exceedances.md)
- [Theorem 19.2 · For β ≥ 0, normalized free energy is negative exactly above the weak-disorder threshold](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt` · [map](DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md)
- [Theorem 19.29 · Negative normalized free energy in strong disorder when σ(β)² G > 1](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_strongDisorder_of_one_lt_variance_mul_green.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_neg_of_strongDisorder_of_one_lt_variance_mul_green` · [map](DirectedPolymer.normalizedFreeEnergy_neg_of_strongDisorder_of_one_lt_variance_mul_green.md)
- [Theorem 19.28 · Short-block tails in strong disorder](../results/DirectedPolymer.logarithmic_short_block_tail_of_strongDisorder.md) · theorem · `DirectedPolymer.logarithmic_short_block_tail_of_strongDisorder` · [map](DirectedPolymer.logarithmic_short_block_tail_of_strongDisorder.md)
- [Theorem 19.30 · Equivalence of strong and very strong disorder above the second-moment threshold](../results/DirectedPolymer.strongDisorder_iff_normalizedFreeEnergy_neg_of_l2CriticalInverseTemperature_lt.md) · theorem · `DirectedPolymer.strongDisorder_iff_normalizedFreeEnergy_neg_of_l2CriticalInverseTemperature_lt` · [map](DirectedPolymer.strongDisorder_iff_normalizedFreeEnergy_neg_of_l2CriticalInverseTemperature_lt.md)
- [Theorem 19.3 · Strong and very strong disorder for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md) · theorem · `DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg` · [map](DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md)
- [Theorem 19.31 · Weak disorder at criticality above the second-moment threshold](../results/DirectedPolymer.weakDisorder_at_criticalInverseTemperature_of_l2CriticalInverseTemperature_lt.md) · theorem · `DirectedPolymer.weakDisorder_at_criticalInverseTemperature_of_l2CriticalInverseTemperature_lt` · [map](DirectedPolymer.weakDisorder_at_criticalInverseTemperature_of_l2CriticalInverseTemperature_lt.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
