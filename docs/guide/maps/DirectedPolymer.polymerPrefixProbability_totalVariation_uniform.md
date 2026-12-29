# Theorem 16.3 · Convergence in mean in total variation, uniformly over initial segment lengths — dependency map

[Interactive map](DirectedPolymer.polymerPrefixProbability_totalVariation_uniform.html) · [Dependency data](DirectedPolymer.polymerPrefixProbability_totalVariation_uniform.json) · [Theorem 16.3 · Convergence in mean in total variation, uniformly over initial segment lengths](../results/DirectedPolymer.polymerPrefixProbability_totalVariation_uniform.md)

## Using the theorem

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.polymerPrefixProbability_totalVariation_uniform
```

One import loads the prerequisites. Assume weak disorder at the given site and admissible β in an independent, identically distributed environment.

Assume weak disorder at x and start at (0,x). Let V be the sum of the absolute differences between the finite-volume and infinite-volume probabilities of all initial segments of length n with N = n + k. For each n and k, E[W∞ V] ≤ 2E[|W_k − W∞|]. As k tends to infinity, the supremum over n of E[V] tends to zero. Take the supremum after averaging over disorder.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Convergence in mean in total variation, uniformly over initial segment lengths” shares an internal proof step with “Finite prefix probability as a partition function ratio”. The public counterpart is outside the dependency count.

“Convergence in mean in total variation, uniformly over initial segment lengths” shares an internal proof step with “Consistency of infinite-volume probabilities of initial segments”. The public counterpart is outside the dependency count.

“Convergence in mean in total variation, uniformly over initial segment lengths” uses “Uniform integrability and the disorder phase”.

The internal step shared with “Finite prefix probability as a partition function ratio” uses “Normalized partition function with a free endpoint”.

The internal step shared with “Consistency of infinite-volume probabilities of initial segments” uses “Infinite-volume initial segment probabilities”.

“Uniform integrability and the disorder phase” uses “Almost sure convergence to a finite limit”.

## All indexed dependencies (41)

### Named in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.14 · Gibbs weight at a single site](../results/DirectedPolymer.gibbsFactor.md) · definition · `DirectedPolymer.gibbsFactor` · [map](DirectedPolymer.gibbsFactor.md)
- [Definition 16.5 · Infinite-volume initial segment probabilities](../results/DirectedPolymer.infiniteVolumePolymerPrefixProbability.md) · definition · `DirectedPolymer.infiniteVolumePolymerPrefixProbability` · [map](DirectedPolymer.infiniteVolumePolymerPrefixProbability.md)
- [Definition 16.7 · Finite-volume initial segment probabilities](../results/DirectedPolymer.polymerPrefixProbability.md) · definition · `DirectedPolymer.polymerPrefixProbability` · [map](DirectedPolymer.polymerPrefixProbability.md)
- [Definition 3.21 · Lower limit of the normalized partition functions](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit.md)
- [Definition 1.3 · Normalized partition function with a free endpoint](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction.md)
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 3.1 · Weak disorder](../results/DirectedPolymer.WeakDisorder.md) · definition · `DirectedPolymer.WeakDisorder` · [map](DirectedPolymer.WeakDisorder.md)

### Through terms in the type

- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)
- [Definition 16.4 · Lower limit of the normalized partition function from a general start](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom.md)
- [Definition 1.55 · Normalized partition function with a fixed endpoint](../results/DirectedPolymer.normalizedPointToPointPartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPointPartitionFunction` · [map](DirectedPolymer.normalizedPointToPointPartitionFunction.md)
- [Definition 1.54 · Field of normalized site weights](../results/DirectedPolymer.normalizedGibbsFactor.md) · definition · `DirectedPolymer.normalizedGibbsFactor` · [map](DirectedPolymer.normalizedGibbsFactor.md)
- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Theorem 1.12 · Positivity of the point-to-plane partition function](../results/DirectedPolymer.pointToPlanePartitionFunction_pos.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_pos` · [map](DirectedPolymer.pointToPlanePartitionFunction_pos.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 3.12 · Space and time shifts of the environment](../results/DirectedPolymer.environmentShift.md) · definition · `DirectedPolymer.environmentShift` · [map](DirectedPolymer.environmentShift.md)
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum` · [map](DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)
- [Definition 1.13 · Polymer measure on paths](../results/DirectedPolymer.polymerMeasure.md) · definition · `DirectedPolymer.polymerMeasure` · [map](DirectedPolymer.polymerMeasure.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

### Additional ingredients in the proof

- [Theorem 1.18 · Point-to-point partition function at zero duration](../results/DirectedPolymer.pointToPointPartitionFunction_zero_duration.md) · theorem · `DirectedPolymer.pointToPointPartitionFunction_zero_duration` · [map](DirectedPolymer.pointToPointPartitionFunction_zero_duration.md)
- [Theorem 1.63 · Real-valued martingale version of the normalized partition function](../results/DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction.md) · theorem · `DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction.md)
- [Theorem 3.17 · Shift invariance of the disorder law](../results/DirectedPolymer.environmentShift_preserves_iid_law.md) · theorem · `DirectedPolymer.environmentShift_preserves_iid_law` · [map](DirectedPolymer.environmentShift_preserves_iid_law.md)
- [Theorem 3.22 · Almost sure convergence of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit.md)
- [Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · definition · `DirectedPolymer.annealedFreeEnergy` · [map](DirectedPolymer.annealedFreeEnergy.md)
- [Theorem 3.14 · Composition of environment shifts](../results/DirectedPolymer.environmentShift_zero_and_comp.md) · theorem · `DirectedPolymer.environmentShift_zero_and_comp` · [map](DirectedPolymer.environmentShift_zero_and_comp.md)
- [Theorem 3.25 · Maximal and fractional moments in strong disorder](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_strong_disorder_consequences.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_strong_disorder_consequences` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_strong_disorder_consequences.md)
- [Theorem 1.21 · Concatenation with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction_concatenation.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_concatenation` · [map](DirectedPolymer.pointToPlanePartitionFunction_concatenation.md)
- [Theorem 1.60 · Mean normalized point-to-plane partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md)
- [Definition 16.6 · Infinite-volume transition probabilities](../results/DirectedPolymer.infiniteVolumePolymerTransitionProbability.md) · definition · `DirectedPolymer.infiniteVolumePolymerTransitionProbability` · [map](DirectedPolymer.infiniteVolumePolymerTransitionProbability.md)
- [Definition 1.57 · Disorder filtration](../results/DirectedPolymer.disorderFiltration.md) · definition · `DirectedPolymer.disorderFiltration` · [map](DirectedPolymer.disorderFiltration.md)
- [Theorem 3.20 · Invariance of the phase under shifts](../results/DirectedPolymer.disorderPhases_environmentShift.md) · theorem · `DirectedPolymer.disorderPhases_environmentShift` · [map](DirectedPolymer.disorderPhases_environmentShift.md)
- [Theorem 3.18 · Disorder phases from the lower limit of the normalized partition function](../results/DirectedPolymer.disorderPhases_iff_lowerLimit.md) · theorem · `DirectedPolymer.disorderPhases_iff_lowerLimit` · [map](DirectedPolymer.disorderPhases_iff_lowerLimit.md)
- [Definition 3.13 · Strong disorder](../results/DirectedPolymer.StrongDisorder.md) · definition · `DirectedPolymer.StrongDisorder` · [map](DirectedPolymer.StrongDisorder.md)
- [Theorem 1.62 · Martingale property of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property.md)
- [Definition 1.56 · Transition probability of the reference walk](../results/DirectedPolymer.referenceWalkTransitionProbability.md) · definition · `DirectedPolymer.referenceWalkTransitionProbability` · [map](DirectedPolymer.referenceWalkTransitionProbability.md)
- [Theorem 3.16 · Translation of normalized partition functions](../results/DirectedPolymer.normalizedPartitionFunctions_environmentShift.md) · theorem · `DirectedPolymer.normalizedPartitionFunctions_environmentShift` · [map](DirectedPolymer.normalizedPartitionFunctions_environmentShift.md)
- [Theorem 3.23 · Uniform integrability and preservation of the mean](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_uniformIntegrable_iff.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_uniformIntegrable_iff` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_uniformIntegrable_iff.md)
- [Theorem 3.2 · Uniform integrability criterion for weak disorder](../results/DirectedPolymer.disorderPhases_iff_uniformIntegrable.md) · theorem · `DirectedPolymer.disorderPhases_iff_uniformIntegrable` · [map](DirectedPolymer.disorderPhases_iff_uniformIntegrable.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 16.11 · Consistency of infinite-volume initial segment probabilities](../results/DirectedPolymer.infiniteVolumePolymerPrefixProbability_consistent.md) · theorem · `DirectedPolymer.infiniteVolumePolymerPrefixProbability_consistent` · [map](DirectedPolymer.infiniteVolumePolymerPrefixProbability_consistent.md)
- [Theorem 16.9 · One-step transitions in infinite volume](../results/DirectedPolymer.infiniteVolumePolymerTransitionProbability_one_step_and_sum.md) · theorem · `DirectedPolymer.infiniteVolumePolymerTransitionProbability_one_step_and_sum` · [map](DirectedPolymer.infiniteVolumePolymerTransitionProbability_one_step_and_sum.md)
- [Theorem 16.12 · Finite-volume initial segment probability as a partition function ratio](../results/DirectedPolymer.polymerPrefixProbability_eq_partition_function_ratio.md) · theorem · `DirectedPolymer.polymerPrefixProbability_eq_partition_function_ratio` · [map](DirectedPolymer.polymerPrefixProbability_eq_partition_function_ratio.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
