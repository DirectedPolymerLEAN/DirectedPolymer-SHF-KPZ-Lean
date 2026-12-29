# Theorem 5.29 · Finite-volume free energy independent of starting site and probability space — dependency map

[Interactive map](DirectedPolymer.normalizedFiniteFreeEnergy_eq_of_iid_laws.html) · [Dependency data](DirectedPolymer.normalizedFiniteFreeEnergy_eq_of_iid_laws.json) · [Theorem 5.29 · Finite-volume free energy independent of starting site and probability space](../results/DirectedPolymer.normalizedFiniteFreeEnergy_eq_of_iid_laws.md)

## Using the theorem

```lean
import DirectedPolymer.FreeEnergy.Limits
#check DirectedPolymer.normalizedFiniteFreeEnergy_eq_of_iid_laws
```

One import loads the prerequisites. Take a fixed step law and integrable disorder. Use real β in the domain of finite exponential moments. For monotonicity both inverse temperatures are nonnegative.

Fix the increment law, common disorder law, admissible β and positive duration. Assume integrable disorder. The expected logarithm of the normalized partition function per step is the same for any two fields whose coordinates are independent with that law, even on different probability spaces and from different starting sites.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Independence of the probability space and starting site” uses “Translation of normalized partition functions”.

“Independence of the probability space and starting site” uses “A shift preserves the joint law”.

“Independence of the probability space and starting site” uses “Normalized free energy at finite duration”.

## All indexed dependencies (18)

### Named in the type

- [Definition 5.20 · Normalized finite-volume free energy](../results/DirectedPolymer.normalizedFiniteFreeEnergy.md) · definition · `DirectedPolymer.normalizedFiniteFreeEnergy` · [map](DirectedPolymer.normalizedFiniteFreeEnergy.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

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
- [Theorem 3.17 · Shift invariance of the disorder law](../results/DirectedPolymer.environmentShift_preserves_iid_law.md) · theorem · `DirectedPolymer.environmentShift_preserves_iid_law` · [map](DirectedPolymer.environmentShift_preserves_iid_law.md)
- [Definition 1.54 · Field of normalized site weights](../results/DirectedPolymer.normalizedGibbsFactor.md) · definition · `DirectedPolymer.normalizedGibbsFactor` · [map](DirectedPolymer.normalizedGibbsFactor.md)
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Definition 3.12 · Space and time shifts of the environment](../results/DirectedPolymer.environmentShift.md) · definition · `DirectedPolymer.environmentShift` · [map](DirectedPolymer.environmentShift.md)
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum` · [map](DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)
- [Theorem 3.16 · Translation of normalized partition functions](../results/DirectedPolymer.normalizedPartitionFunctions_environmentShift.md) · theorem · `DirectedPolymer.normalizedPartitionFunctions_environmentShift` · [map](DirectedPolymer.normalizedPartitionFunctions_environmentShift.md)

## Used by (7)

### Free energy and critical points

- [Theorem 5.39 · Continuity and uniform convergence of free energies](../results/DirectedPolymer.freeEnergy_continuous_and_tendstoUniformly.md) · theorem · `DirectedPolymer.freeEnergy_continuous_and_tendstoUniformly` · [map](DirectedPolymer.freeEnergy_continuous_and_tendstoUniformly.md)
- [Theorem 5.2 · Zero normalized free energy up to the critical point](../results/DirectedPolymer.normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature` · [map](DirectedPolymer.normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature.md)
- [Theorem 5.37 · Variation of finite-volume normalized free energy](../results/DirectedPolymer.normalizedFiniteFreeEnergy_sub_bounds.md) · theorem · `DirectedPolymer.normalizedFiniteFreeEnergy_sub_bounds` · [map](DirectedPolymer.normalizedFiniteFreeEnergy_sub_bounds.md)
- [Theorem 5.38 · Variation of limiting normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_sub_bounds.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_sub_bounds` · [map](DirectedPolymer.normalizedFreeEnergy_sub_bounds.md)

### Changes of measure and negative free energy

- [Theorem 19.32 · Weak disorder at the critical inverse temperature for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature.md) · theorem · `DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature` · [map](DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature.md)
- [Theorem 19.2 · For β ≥ 0, normalized free energy is negative exactly above the weak-disorder threshold](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt` · [map](DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md)
- [Theorem 19.31 · Weak disorder at criticality above the second-moment threshold](../results/DirectedPolymer.weakDisorder_at_criticalInverseTemperature_of_l2CriticalInverseTemperature_lt.md) · theorem · `DirectedPolymer.weakDisorder_at_criticalInverseTemperature_of_l2CriticalInverseTemperature_lt` · [map](DirectedPolymer.weakDisorder_at_criticalInverseTemperature_of_l2CriticalInverseTemperature_lt.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
