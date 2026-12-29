# Theorem 12.9 · Limiting mean identity and crossing probability bound — dependency map

[Interactive map](DirectedPolymer.normalizedPointToPlane_first_crossing_identity_and_probability_le.html) · [Dependency data](DirectedPolymer.normalizedPointToPlane_first_crossing_identity_and_probability_le.json) · [Theorem 12.9 · Limiting mean identity and crossing probability bound](../results/DirectedPolymer.normalizedPointToPlane_first_crossing_identity_and_probability_le.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.FirstCrossings.A2
#check DirectedPolymer.normalizedPointToPlane_first_crossing_identity_and_probability_le
```

One import loads the prerequisites. Use the given walk law, an independent environment of common law ν and an admissible β. Fix the starting site unless the bound explicitly ranges over starts. The fixed crossing level A exceeds one.

The expected crossing value plus the expectation of W∞ on paths that never cross equals one. The probability of ever reaching the level A is at most 1/A.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“The limiting crossing identity and a probability bound” shares an internal proof step with “Decomposing the mean at a first crossing”. The public counterpart is outside the dependency count.

“The limiting crossing identity and a probability bound” uses “Almost sure convergence to a finite limit”.

“The limiting crossing identity and a probability bound” uses “The first crossing is a stopping time”.

The internal step shared with “Decomposing the mean at a first crossing” uses “First crossing and the value reached”.

“Almost sure convergence to a finite limit” uses “The martingale property in the disorder filtration”.

“The first crossing is a stopping time” uses “First positive crossing time”.

## All indexed dependencies (27)

### Named in the type

- [Definition 12.4 · First crossing time after time zero](../results/DirectedPolymer.firstCrossingTime.md) · definition · `DirectedPolymer.firstCrossingTime` · [map](DirectedPolymer.firstCrossingTime.md)
- [Definition 3.21 · Lower limit of the normalized partition functions](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit.md)
- [Definition 1.3 · Normalized partition function with a free endpoint](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 12.5 · Value at the first crossing](../results/DirectedPolymer.valueAtFirstCrossing.md) · definition · `DirectedPolymer.valueAtFirstCrossing` · [map](DirectedPolymer.valueAtFirstCrossing.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.14 · Gibbs weight at a single site](../results/DirectedPolymer.gibbsFactor.md) · definition · `DirectedPolymer.gibbsFactor` · [map](DirectedPolymer.gibbsFactor.md)
- [Definition 1.55 · Normalized partition function with a fixed endpoint](../results/DirectedPolymer.normalizedPointToPointPartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPointPartitionFunction` · [map](DirectedPolymer.normalizedPointToPointPartitionFunction.md)
- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

### Additional ingredients in the proof

- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)
- [Theorem 1.63 · Real-valued martingale version of the normalized partition function](../results/DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction.md) · theorem · `DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction.md)
- [Theorem 3.22 · Almost sure convergence of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit.md)
- [Theorem 1.19 · Point-to-plane partition function at zero duration](../results/DirectedPolymer.pointToPlanePartitionFunction_zero_duration.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_zero_duration` · [map](DirectedPolymer.pointToPlanePartitionFunction_zero_duration.md)
- [Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · definition · `DirectedPolymer.annealedFreeEnergy` · [map](DirectedPolymer.annealedFreeEnergy.md)
- [Theorem 1.21 · Concatenation with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction_concatenation.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_concatenation` · [map](DirectedPolymer.pointToPlanePartitionFunction_concatenation.md)
- [Theorem 12.6 · Characterization of the first crossing time](../results/DirectedPolymer.firstCrossingTime_and_valueAtFirstCrossing.md) · theorem · `DirectedPolymer.firstCrossingTime_and_valueAtFirstCrossing` · [map](DirectedPolymer.firstCrossingTime_and_valueAtFirstCrossing.md)
- [Theorem 1.60 · Mean normalized point-to-plane partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md)
- [Definition 1.57 · Disorder filtration](../results/DirectedPolymer.disorderFiltration.md) · definition · `DirectedPolymer.disorderFiltration` · [map](DirectedPolymer.disorderFiltration.md)
- [Definition 1.54 · Field of normalized site weights](../results/DirectedPolymer.normalizedGibbsFactor.md) · definition · `DirectedPolymer.normalizedGibbsFactor` · [map](DirectedPolymer.normalizedGibbsFactor.md)
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum` · [map](DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)
- [Theorem 12.7 · The first crossing is a stopping time](../results/DirectedPolymer.isStoppingTime_firstCrossingTime_normalizedPointToPlane.md) · theorem · `DirectedPolymer.isStoppingTime_firstCrossingTime_normalizedPointToPlane` · [map](DirectedPolymer.isStoppingTime_firstCrossingTime_normalizedPointToPlane.md)
- [Theorem 1.62 · Martingale property of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property.md)

## Used by (2)

### Crossings and moments in weak disorder

- [Theorem 12.14 · Positive moments of the supremum of |log Wₙ|](../results/DirectedPolymer.normalizedPointToPlane_log_maximal_moment_lt_top.md) · theorem · `DirectedPolymer.normalizedPointToPlane_log_maximal_moment_lt_top` · [map](DirectedPolymer.normalizedPointToPlane_log_maximal_moment_lt_top.md)
- [Theorem 12.15 · Almost sure and Lᵖ convergence of log Wₙ for every p > 0](../results/DirectedPolymer.normalizedPointToPlane_log_tendsto_Lp.md) · theorem · `DirectedPolymer.normalizedPointToPlane_log_tendsto_Lp` · [map](DirectedPolymer.normalizedPointToPlane_log_tendsto_Lp.md)

## Common internal steps outside the counts

- [Theorem 12.10 · Disorder phases from the mean at the first crossing](../results/DirectedPolymer.disorderPhases_iff_first_crossing_mean.md) · theorem · `DirectedPolymer.disorderPhases_iff_first_crossing_mean` · [map](DirectedPolymer.disorderPhases_iff_first_crossing_mean.md)
- [Theorem 12.8 · Decomposition of the mean at the first crossing](../results/DirectedPolymer.normalizedPointToPlane_first_crossing_decomposition.md) · theorem · `DirectedPolymer.normalizedPointToPlane_first_crossing_decomposition` · [map](DirectedPolymer.normalizedPointToPlane_first_crossing_decomposition.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
