# Definition 7.2 · Size bias by the normalized partition function — dependency map

[Interactive map](DirectedPolymer.sizeBiasedDisorderMeasure.html) · [Dependency data](DirectedPolymer.sizeBiasedDisorderMeasure.json) · [Definition 7.2 · Size bias by the normalized partition function](../results/DirectedPolymer.sizeBiasedDisorderMeasure.md)

## Using the definition

```lean
import DirectedPolymer.SizeBiasedDisorder
#check DirectedPolymer.sizeBiasedDisorderMeasure
```

One import loads the prerequisites. The event bound applies to any nonnegative density of mean one. In the polymer application the density is the normalized partition function with a free endpoint on a fixed interval. Probability and expectation statements for the polymer use independent coordinates of law ν, apart from the empty interval.

Weight the environment measure by the normalized point-to-plane partition function for a walk starting at x at time m and ending at time N. The definition alone imposes no independence on the field.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Biasing the disorder by the partition function” uses “Normalized partition function with a free endpoint”.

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

## Used by (31)

### Changes of measure and coarse graining

- [Theorem 7.12 · Square-root moment bound from a short-block tail](../results/DirectedPolymer.exists_small_sqrt_moment_simpleSymmetric_of_logarithmic_short_block_tail.md) · theorem · `DirectedPolymer.exists_small_sqrt_moment_simpleSymmetric_of_logarithmic_short_block_tail` · [map](DirectedPolymer.exists_small_sqrt_moment_simpleSymmetric_of_logarithmic_short_block_tail.md)
- [Theorem 7.21 · Fractional moment bound for the normalized partition function via an event](../results/DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_sizeBiasedDisorderMeasure_event.md) · theorem · `DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_sizeBiasedDisorderMeasure_event` · [map](DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_sizeBiasedDisorderMeasure_event.md)
- [Theorem 7.32 · Size-biased field by replacement along the path](../results/DirectedPolymer.sizeBiasedDisorderMeasure_spine_representation.md) · theorem · `DirectedPolymer.sizeBiasedDisorderMeasure_spine_representation` · [map](DirectedPolymer.sizeBiasedDisorderMeasure_spine_representation.md)
- [Theorem 7.31 · Joint law by replacement along the path](../results/DirectedPolymer.sizeBiasedPathDisorderMeasure_spine_representation.md) · theorem · `DirectedPolymer.sizeBiasedPathDisorderMeasure_spine_representation` · [map](DirectedPolymer.sizeBiasedPathDisorderMeasure_spine_representation.md)
- [Theorem 7.15 · Event probabilities under size bias](../results/DirectedPolymer.sizeBiasedDisorderMeasure_spec.md) · theorem · `DirectedPolymer.sizeBiasedDisorderMeasure_spec` · [map](DirectedPolymer.sizeBiasedDisorderMeasure_spec.md)
- [Theorem 7.34 · Independence of block partition functions along a path](../results/DirectedPolymer.iIndepFun_and_identDistrib_partitionFunction_along_spine.md) · theorem · `DirectedPolymer.iIndepFun_and_identDistrib_partitionFunction_along_spine` · [map](DirectedPolymer.iIndepFun_and_identDistrib_partitionFunction_along_spine.md)
- [Theorem 7.18 · Integrability under size bias](../results/DirectedPolymer.integrable_sizeBiasedDisorderMeasure_iff.md) · theorem · `DirectedPolymer.integrable_sizeBiasedDisorderMeasure_iff` · [map](DirectedPolymer.integrable_sizeBiasedDisorderMeasure_iff.md)
- [Theorem 7.35 · Probability that no block partition function exceeds a threshold along the distinguished path](../results/DirectedPolymer.probability_all_partitionFunctions_along_spine_le.md) · theorem · `DirectedPolymer.probability_all_partitionFunctions_along_spine_le` · [map](DirectedPolymer.probability_all_partitionFunctions_along_spine_le.md)
- [Theorem 7.17 · Nonnegative integrals under size bias](../results/DirectedPolymer.lintegral_sizeBiasedDisorderMeasure.md) · theorem · `DirectedPolymer.lintegral_sizeBiasedDisorderMeasure` · [map](DirectedPolymer.lintegral_sizeBiasedDisorderMeasure.md)
- [Theorem 7.19 · Real expectations under size bias](../results/DirectedPolymer.integral_sizeBiasedDisorderMeasure.md) · theorem · `DirectedPolymer.integral_sizeBiasedDisorderMeasure` · [map](DirectedPolymer.integral_sizeBiasedDisorderMeasure.md)
- [Theorem 7.16 · Size bias over an empty interval](../results/DirectedPolymer.sizeBiasedDisorderMeasure_self.md) · theorem · `DirectedPolymer.sizeBiasedDisorderMeasure_self` · [map](DirectedPolymer.sizeBiasedDisorderMeasure_self.md)
- [Theorem 7.23 · Environment marginal under size bias](../results/DirectedPolymer.sizeBiasedPathDisorderMeasure_map_snd.md) · theorem · `DirectedPolymer.sizeBiasedPathDisorderMeasure_map_snd` · [map](DirectedPolymer.sizeBiasedPathDisorderMeasure_map_snd.md)

### Collision and entropy criteria

- [Theorem 10.2 · Entropy criterion for strong disorder](../results/DirectedPolymer.strongDisorder_of_incrementEntropy_lt_klDiv.md) · theorem · `DirectedPolymer.strongDisorder_of_incrementEntropy_lt_klDiv` · [map](DirectedPolymer.strongDisorder_of_incrementEntropy_lt_klDiv.md)
- [Theorem 10.7 · Collision criterion for vanishing critical inverse temperatures](../results/DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top.md) · theorem · `DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top` · [map](DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top.md)
- [Theorem 10.1 · Recurrent collisions imply strong disorder for nonconstant disorder and admissible β ≠ 0](../results/DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top.md) · theorem · `DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top` · [map](DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top.md)
- [Theorem 10.11 · Strong disorder and divergence in probability of Wₙ under size bias](../results/DirectedPolymer.strongDisorder_iff_sizeBiased_tail_tendsto_one.md) · theorem · `DirectedPolymer.strongDisorder_iff_sizeBiased_tail_tendsto_one` · [map](DirectedPolymer.strongDisorder_iff_sizeBiased_tail_tendsto_one.md)
- [Theorem 10.6 · Simultaneous vanishing of the two critical inverse temperatures](../results/DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero.md) · theorem · `DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero` · [map](DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero.md)

### Changes of measure and negative free energy

- [Theorem 19.13 · Fractional moment bound from a block event](../results/DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_block_tail.md) · theorem · `DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_block_tail` · [map](DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_block_tail.md)
- [Theorem 19.15 · Short-block criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_logarithmic_short_block_tail.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_neg_of_logarithmic_short_block_tail` · [map](DirectedPolymer.normalizedFreeEnergy_neg_of_logarithmic_short_block_tail.md)
- [Theorem 19.1 · Single-event criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell` · [map](DirectedPolymer.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell.md)
- [Theorem 19.11 · Union bound for a block exceedance](../results/DirectedPolymer.probability_blockPartitionFunctionExceedanceEvent_le.md) · theorem · `DirectedPolymer.probability_blockPartitionFunctionExceedanceEvent_le` · [map](DirectedPolymer.probability_blockPartitionFunctionExceedanceEvent_le.md)
- [Theorem 19.32 · Weak disorder at the critical inverse temperature for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature.md) · theorem · `DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature` · [map](DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature.md)
- [Theorem 19.14 · Decay of fractional moments from a short-block tail bound](../results/DirectedPolymer.tendsto_mul_integral_rpow_of_logarithmic_short_block_tail.md) · theorem · `DirectedPolymer.tendsto_mul_integral_rpow_of_logarithmic_short_block_tail` · [map](DirectedPolymer.tendsto_mul_integral_rpow_of_logarithmic_short_block_tail.md)
- [Theorem 19.2 · For β ≥ 0, normalized free energy is negative exactly above the weak-disorder threshold](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt` · [map](DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md)
- [Theorem 19.29 · Negative normalized free energy in strong disorder when σ(β)² G > 1](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_strongDisorder_of_one_lt_variance_mul_green.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_neg_of_strongDisorder_of_one_lt_variance_mul_green` · [map](DirectedPolymer.normalizedFreeEnergy_neg_of_strongDisorder_of_one_lt_variance_mul_green.md)
- [Theorem 19.30 · Equivalence of strong and very strong disorder above the second-moment threshold](../results/DirectedPolymer.strongDisorder_iff_normalizedFreeEnergy_neg_of_l2CriticalInverseTemperature_lt.md) · theorem · `DirectedPolymer.strongDisorder_iff_normalizedFreeEnergy_neg_of_l2CriticalInverseTemperature_lt` · [map](DirectedPolymer.strongDisorder_iff_normalizedFreeEnergy_neg_of_l2CriticalInverseTemperature_lt.md)
- [Theorem 19.3 · Strong and very strong disorder for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md) · theorem · `DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg` · [map](DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md)
- [Theorem 19.10 · Tail probabilities under size bias](../results/DirectedPolymer.mul_probability_lt_normalizedPointToPlanePartitionFunction_le_sizeBiasedDisorderMeasure.md) · theorem · `DirectedPolymer.mul_probability_lt_normalizedPointToPlanePartitionFunction_le_sizeBiasedDisorderMeasure` · [map](DirectedPolymer.mul_probability_lt_normalizedPointToPlanePartitionFunction_le_sizeBiasedDisorderMeasure.md)
- [Theorem 19.12 · Probability of no block exceedance under size bias](../results/DirectedPolymer.sizeBiasedDisorderMeasure_compl_blockPartitionFunctionExceedanceEvent_le.md) · theorem · `DirectedPolymer.sizeBiasedDisorderMeasure_compl_blockPartitionFunctionExceedanceEvent_le` · [map](DirectedPolymer.sizeBiasedDisorderMeasure_compl_blockPartitionFunctionExceedanceEvent_le.md)
- [Theorem 19.8 · Single-event criterion at exponent one half for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_le_neg_two_mul_log_two_div_of_sizeBiasedDisorderMeasure_event.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_le_neg_two_mul_log_two_div_of_sizeBiasedDisorderMeasure_event` · [map](DirectedPolymer.normalizedFreeEnergy_le_neg_two_mul_log_two_div_of_sizeBiasedDisorderMeasure_event.md)
- [Theorem 19.31 · Weak disorder at criticality above the second-moment threshold](../results/DirectedPolymer.weakDisorder_at_criticalInverseTemperature_of_l2CriticalInverseTemperature_lt.md) · theorem · `DirectedPolymer.weakDisorder_at_criticalInverseTemperature_of_l2CriticalInverseTemperature_lt` · [map](DirectedPolymer.weakDisorder_at_criticalInverseTemperature_of_l2CriticalInverseTemperature_lt.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
