# Theorem 16.11 · Consistency of infinite-volume initial segment probabilities — dependency map

[Interactive map](DirectedPolymer.infiniteVolumePolymerPrefixProbability_consistent.html) · [Dependency data](DirectedPolymer.infiniteVolumePolymerPrefixProbability_consistent.json) · [Theorem 16.11 · Consistency of infinite-volume initial segment probabilities](../results/DirectedPolymer.infiniteVolumePolymerPrefixProbability_consistent.md)

## Using the theorem

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.infiniteVolumePolymerPrefixProbability_consistent
```

One import loads the prerequisites. Assume weak disorder at the given site and admissible β in an independent, identically distributed environment.

Under weak disorder, almost surely for every start and every finite length the initial segment probabilities sum to one. For any longer length, summing over all extensions of a given segment recovers its probability.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Consistency of infinite-volume probabilities of initial segments” uses “Infinite-volume initial segment probabilities”.

“Consistency of infinite-volume probabilities of initial segments” shares an internal proof step with “One-step transitions in infinite volume”. The public counterpart is outside the dependency count.

“Consistency of infinite-volume probabilities of initial segments” shares an internal proof step with “Decomposing the limiting partition function at an intermediate time”. The public counterpart is outside the dependency count.

The internal step shared with “One-step transitions in infinite volume” uses “Infinite-volume transition probabilities”.

The internal step shared with “Decomposing the limiting partition function at an intermediate time” uses “Lower limit of the normalized partition function from a general start”.

## All indexed dependencies (35)

### Named in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 16.5 · Infinite-volume initial segment probabilities](../results/DirectedPolymer.infiniteVolumePolymerPrefixProbability.md) · definition · `DirectedPolymer.infiniteVolumePolymerPrefixProbability` · [map](DirectedPolymer.infiniteVolumePolymerPrefixProbability.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 3.1 · Weak disorder](../results/DirectedPolymer.WeakDisorder.md) · definition · `DirectedPolymer.WeakDisorder` · [map](DirectedPolymer.WeakDisorder.md)

### Through terms in the type

- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)
- [Definition 1.14 · Gibbs weight at a single site](../results/DirectedPolymer.gibbsFactor.md) · definition · `DirectedPolymer.gibbsFactor` · [map](DirectedPolymer.gibbsFactor.md)
- [Definition 3.21 · Lower limit of the normalized partition functions](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit.md)
- [Definition 16.4 · Lower limit of the normalized partition function from a general start](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom.md)
- [Definition 1.55 · Normalized partition function with a fixed endpoint](../results/DirectedPolymer.normalizedPointToPointPartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPointPartitionFunction` · [map](DirectedPolymer.normalizedPointToPointPartitionFunction.md)
- [Definition 1.3 · Normalized partition function with a free endpoint](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction.md)
- [Definition 1.54 · Field of normalized site weights](../results/DirectedPolymer.normalizedGibbsFactor.md) · definition · `DirectedPolymer.normalizedGibbsFactor` · [map](DirectedPolymer.normalizedGibbsFactor.md)
- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 3.12 · Space and time shifts of the environment](../results/DirectedPolymer.environmentShift.md) · definition · `DirectedPolymer.environmentShift` · [map](DirectedPolymer.environmentShift.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

### Additional ingredients in the proof

- [Theorem 1.18 · Point-to-point partition function at zero duration](../results/DirectedPolymer.pointToPointPartitionFunction_zero_duration.md) · theorem · `DirectedPolymer.pointToPointPartitionFunction_zero_duration` · [map](DirectedPolymer.pointToPointPartitionFunction_zero_duration.md)
- [Theorem 1.63 · Real-valued martingale version of the normalized partition function](../results/DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction.md) · theorem · `DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction.md)
- [Theorem 3.17 · Shift invariance of the disorder law](../results/DirectedPolymer.environmentShift_preserves_iid_law.md) · theorem · `DirectedPolymer.environmentShift_preserves_iid_law` · [map](DirectedPolymer.environmentShift_preserves_iid_law.md)
- [Theorem 3.22 · Almost sure convergence of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit.md)
- [Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · definition · `DirectedPolymer.annealedFreeEnergy` · [map](DirectedPolymer.annealedFreeEnergy.md)
- [Theorem 3.14 · Composition of environment shifts](../results/DirectedPolymer.environmentShift_zero_and_comp.md) · theorem · `DirectedPolymer.environmentShift_zero_and_comp` · [map](DirectedPolymer.environmentShift_zero_and_comp.md)
- [Theorem 1.21 · Concatenation with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction_concatenation.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_concatenation` · [map](DirectedPolymer.pointToPlanePartitionFunction_concatenation.md)
- [Theorem 1.60 · Mean normalized point-to-plane partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_first_moment.md)
- [Definition 16.6 · Infinite-volume transition probabilities](../results/DirectedPolymer.infiniteVolumePolymerTransitionProbability.md) · definition · `DirectedPolymer.infiniteVolumePolymerTransitionProbability` · [map](DirectedPolymer.infiniteVolumePolymerTransitionProbability.md)
- [Definition 1.57 · Disorder filtration](../results/DirectedPolymer.disorderFiltration.md) · definition · `DirectedPolymer.disorderFiltration` · [map](DirectedPolymer.disorderFiltration.md)
- [Theorem 3.20 · Invariance of the phase under shifts](../results/DirectedPolymer.disorderPhases_environmentShift.md) · theorem · `DirectedPolymer.disorderPhases_environmentShift` · [map](DirectedPolymer.disorderPhases_environmentShift.md)
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Theorem 3.18 · Disorder phases from the lower limit of the normalized partition function](../results/DirectedPolymer.disorderPhases_iff_lowerLimit.md) · theorem · `DirectedPolymer.disorderPhases_iff_lowerLimit` · [map](DirectedPolymer.disorderPhases_iff_lowerLimit.md)
- [Definition 3.13 · Strong disorder](../results/DirectedPolymer.StrongDisorder.md) · definition · `DirectedPolymer.StrongDisorder` · [map](DirectedPolymer.StrongDisorder.md)
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum` · [map](DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)
- [Theorem 1.62 · Martingale property of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property.md)
- [Definition 1.56 · Transition probability of the reference walk](../results/DirectedPolymer.referenceWalkTransitionProbability.md) · definition · `DirectedPolymer.referenceWalkTransitionProbability` · [map](DirectedPolymer.referenceWalkTransitionProbability.md)
- [Theorem 3.16 · Translation of normalized partition functions](../results/DirectedPolymer.normalizedPartitionFunctions_environmentShift.md) · theorem · `DirectedPolymer.normalizedPartitionFunctions_environmentShift` · [map](DirectedPolymer.normalizedPartitionFunctions_environmentShift.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 16.2 · Almost sure convergence in total variation on each fixed initial segment](../results/DirectedPolymer.ae_tendsto_polymerPrefixProbability_totalVariation.md) · theorem · `DirectedPolymer.ae_tendsto_polymerPrefixProbability_totalVariation` · [map](DirectedPolymer.ae_tendsto_polymerPrefixProbability_totalVariation.md)
- [Theorem 16.1 · Existence of the infinite-volume polymer measure](../results/DirectedPolymer.exists_infiniteVolumePolymerMeasure.md) · theorem · `DirectedPolymer.exists_infiniteVolumePolymerMeasure` · [map](DirectedPolymer.exists_infiniteVolumePolymerMeasure.md)
- [Theorem 16.9 · One-step transitions in infinite volume](../results/DirectedPolymer.infiniteVolumePolymerTransitionProbability_one_step_and_sum.md) · theorem · `DirectedPolymer.infiniteVolumePolymerTransitionProbability_one_step_and_sum` · [map](DirectedPolymer.infiniteVolumePolymerTransitionProbability_one_step_and_sum.md)
- [Theorem 16.8 · Decomposition of the limiting partition function at an intermediate time](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom_restart.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom_restart` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimitFrom_restart.md)
- [Theorem 16.3 · Convergence in mean in total variation, uniformly over initial segment lengths](../results/DirectedPolymer.polymerPrefixProbability_totalVariation_uniform.md) · theorem · `DirectedPolymer.polymerPrefixProbability_totalVariation_uniform` · [map](DirectedPolymer.polymerPrefixProbability_totalVariation_uniform.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
