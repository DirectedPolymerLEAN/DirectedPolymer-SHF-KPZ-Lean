# Theorem 19.13 · Fractional moment bound from a block event — dependency map

[Interactive map](DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_block_tail.html) · [Dependency data](DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_block_tail.json) · [Theorem 19.13 · Fractional moment bound from a block event](../results/DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_block_tail.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.ShortBlockTails.FractionalMomentBound
#check DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_block_tail
```

One import loads the prerequisites. Use the given walk law, an independent environment of common law ν and an admissible β. Fix the starting site unless the bound explicitly ranges over starts.

Fix a real number ρ, a level u > 0 and a finite set of sites Λ. Assume that the normalized partition function from the origin at time zero over s steps strictly exceeds u with probability at least u^(−1−ρ). Take k consecutive blocks of duration s starting at time m, with m + ks ≤ N for terminal time N. Let E be the event that the reference walk is outside Λ at some block start, with walk probability P(E). For 0 < θ < 1 the moment of order θ over the full interval is at most (k |Λ| / u)^(1−θ) + (P(E) + exp(−k u^(−ρ)))^θ.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“A fractional moment bound from a block event” uses “Fractional moment bound for the normalized partition function via an event”.

“A fractional moment bound from a block event” shares an internal proof step with “The block complement under size bias”. The public counterpart is outside the dependency count.

“A fractional moment bound from a block event” shares an internal proof step with “Tail probabilities under size bias”. The public counterpart is outside the dependency count.

The internal step shared with “The block complement under size bias” uses “Probability that no block partition function exceeds a threshold along the distinguished path”.

## All indexed dependencies (32)

### Named in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.3 · Normalized partition function with a free endpoint](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Through terms in the type

- [Definition 1.14 · Gibbs weight at a single site](../results/DirectedPolymer.gibbsFactor.md) · definition · `DirectedPolymer.gibbsFactor` · [map](DirectedPolymer.gibbsFactor.md)
- [Definition 1.55 · Normalized partition function with a fixed endpoint](../results/DirectedPolymer.normalizedPointToPointPartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPointPartitionFunction` · [map](DirectedPolymer.normalizedPointToPointPartitionFunction.md)
- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

### Additional ingredients in the proof

- [Definition 7.28 · A block viewed from the current path position](../results/DirectedPolymer.spineBlock.md) · definition · `DirectedPolymer.spineBlock` · [map](DirectedPolymer.spineBlock.md)
- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)
- [Theorem 7.21 · Fractional moment bound for the normalized partition function via an event](../results/DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_sizeBiasedDisorderMeasure_event.md) · theorem · `DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_sizeBiasedDisorderMeasure_event` · [map](DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_sizeBiasedDisorderMeasure_event.md)
- [Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · definition · `DirectedPolymer.annealedFreeEnergy` · [map](DirectedPolymer.annealedFreeEnergy.md)
- [Definition 7.2 · Size bias by the normalized partition function](../results/DirectedPolymer.sizeBiasedDisorderMeasure.md) · definition · `DirectedPolymer.sizeBiasedDisorderMeasure` · [map](DirectedPolymer.sizeBiasedDisorderMeasure.md)
- [Definition 5.4 · Density for a finite exponential tilt](../results/DirectedPolymer.finiteEnvironmentTiltDensity.md) · definition · `DirectedPolymer.finiteEnvironmentTiltDensity` · [map](DirectedPolymer.finiteEnvironmentTiltDensity.md)
- [Theorem 7.15 · Event probabilities under size bias](../results/DirectedPolymer.sizeBiasedDisorderMeasure_spec.md) · theorem · `DirectedPolymer.sizeBiasedDisorderMeasure_spec` · [map](DirectedPolymer.sizeBiasedDisorderMeasure_spec.md)
- [Definition 7.13 · Exceedance event over successive blocks](../results/DirectedPolymer.blockPartitionFunctionExceedanceEvent.md) · definition · `DirectedPolymer.blockPartitionFunctionExceedanceEvent` · [map](DirectedPolymer.blockPartitionFunctionExceedanceEvent.md)
- [Theorem 1.60 · Mean normalized point-to-plane partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md)
- [Theorem 5.7 · Independence and one-site laws after tilting](../results/DirectedPolymer.iIndepFun_and_identDistrib_finite_environment_tilt.md) · theorem · `DirectedPolymer.iIndepFun_and_identDistrib_finite_environment_tilt` · [map](DirectedPolymer.iIndepFun_and_identDistrib_finite_environment_tilt.md)
- [Definition 7.22 · Joint measure of the path and environment under size bias](../results/DirectedPolymer.sizeBiasedPathDisorderMeasure.md) · definition · `DirectedPolymer.sizeBiasedPathDisorderMeasure` · [map](DirectedPolymer.sizeBiasedPathDisorderMeasure.md)
- [Theorem 7.35 · Probability that no block partition function exceeds a threshold along the distinguished path](../results/DirectedPolymer.probability_all_partitionFunctions_along_spine_le.md) · theorem · `DirectedPolymer.probability_all_partitionFunctions_along_spine_le` · [map](DirectedPolymer.probability_all_partitionFunctions_along_spine_le.md)
- [Definition 1.54 · Field of normalized site weights](../results/DirectedPolymer.normalizedGibbsFactor.md) · definition · `DirectedPolymer.normalizedGibbsFactor` · [map](DirectedPolymer.normalizedGibbsFactor.md)
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Definition 7.25 · Sites visited by the distinguished path](../results/DirectedPolymer.spineSites.md) · definition · `DirectedPolymer.spineSites` · [map](DirectedPolymer.spineSites.md)
- [Definition 3.12 · Space and time shifts of the environment](../results/DirectedPolymer.environmentShift.md) · definition · `DirectedPolymer.environmentShift` · [map](DirectedPolymer.environmentShift.md)
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum` · [map](DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)
- [Theorem 7.23 · Environment marginal under size bias](../results/DirectedPolymer.sizeBiasedPathDisorderMeasure_map_snd.md) · theorem · `DirectedPolymer.sizeBiasedPathDisorderMeasure_map_snd` · [map](DirectedPolymer.sizeBiasedPathDisorderMeasure_map_snd.md)
- [Theorem 7.24 · Path marginal under size bias](../results/DirectedPolymer.sizeBiasedPathDisorderMeasure_spec.md) · theorem · `DirectedPolymer.sizeBiasedPathDisorderMeasure_spec` · [map](DirectedPolymer.sizeBiasedPathDisorderMeasure_spec.md)
- [Theorem 5.6 · Probability measure under a finite exponential tilt](../results/DirectedPolymer.finite_environment_tilt_eq_withDensity_and_isProbabilityMeasure.md) · theorem · `DirectedPolymer.finite_environment_tilt_eq_withDensity_and_isProbabilityMeasure` · [map](DirectedPolymer.finite_environment_tilt_eq_withDensity_and_isProbabilityMeasure.md)
- [Definition 7.26 · Tilting the field along a fixed path](../results/DirectedPolymer.pathTiltedDisorderMeasure.md) · definition · `DirectedPolymer.pathTiltedDisorderMeasure` · [map](DirectedPolymer.pathTiltedDisorderMeasure.md)
- [Theorem 3.16 · Translation of normalized partition functions](../results/DirectedPolymer.normalizedPartitionFunctions_environmentShift.md) · theorem · `DirectedPolymer.normalizedPartitionFunctions_environmentShift` · [map](DirectedPolymer.normalizedPartitionFunctions_environmentShift.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 19.10 · Tail probabilities under size bias](../results/DirectedPolymer.mul_probability_lt_normalizedPointToPlanePartitionFunction_le_sizeBiasedDisorderMeasure.md) · theorem · `DirectedPolymer.mul_probability_lt_normalizedPointToPlanePartitionFunction_le_sizeBiasedDisorderMeasure` · [map](DirectedPolymer.mul_probability_lt_normalizedPointToPlanePartitionFunction_le_sizeBiasedDisorderMeasure.md)
- [Theorem 19.11 · Union bound for a block exceedance](../results/DirectedPolymer.probability_blockPartitionFunctionExceedanceEvent_le.md) · theorem · `DirectedPolymer.probability_blockPartitionFunctionExceedanceEvent_le` · [map](DirectedPolymer.probability_blockPartitionFunctionExceedanceEvent_le.md)
- [Theorem 19.12 · Probability of no block exceedance under size bias](../results/DirectedPolymer.sizeBiasedDisorderMeasure_compl_blockPartitionFunctionExceedanceEvent_le.md) · theorem · `DirectedPolymer.sizeBiasedDisorderMeasure_compl_blockPartitionFunctionExceedanceEvent_le` · [map](DirectedPolymer.sizeBiasedDisorderMeasure_compl_blockPartitionFunctionExceedanceEvent_le.md)
- [Theorem 19.14 · Decay of fractional moments from a short-block tail bound](../results/DirectedPolymer.tendsto_mul_integral_rpow_of_logarithmic_short_block_tail.md) · theorem · `DirectedPolymer.tendsto_mul_integral_rpow_of_logarithmic_short_block_tail` · [map](DirectedPolymer.tendsto_mul_integral_rpow_of_logarithmic_short_block_tail.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
