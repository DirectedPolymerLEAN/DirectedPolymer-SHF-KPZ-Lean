# Theorem 5.26 · Deterministic limit of the logarithm of Wₙ per step — dependency map

[Interactive map](DirectedPolymer.exists_unique_normalized_free_energy_ae_L1_limit.html) · [Dependency data](DirectedPolymer.exists_unique_normalized_free_energy_ae_L1_limit.json) · [Theorem 5.26 · Deterministic limit of the logarithm of Wₙ per step](../results/DirectedPolymer.exists_unique_normalized_free_energy_ae_L1_limit.md)

## Using the theorem

```lean
import DirectedPolymer.FreeEnergy
#check DirectedPolymer.exists_unique_normalized_free_energy_ae_L1_limit
```

One import loads the prerequisites. Use integrable disorder and admissible β. The almost sure and mean convergence result adds an exponential moment in the opposite direction. The endpoint criterion uses a sum of fractional moments.

Suppose the disorder is integrable and has finite exponential moments at β and at −δβ for some 0 < δ ≤ 1. Then (log W_(N))/N converges almost surely for all starting sites and in mean for each fixed site to the same deterministic limit.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Deterministic limit of the logarithm of Wₙ per step” uses “Normalized free energy at finite duration”.

“Deterministic limit of the logarithm of Wₙ per step” uses “A shift preserves the joint law”.

“Deterministic limit of the logarithm of Wₙ per step” uses “Translation of normalized partition functions”.

“Normalized free energy at finite duration” uses “Normalized partition function with a free endpoint”.

## All indexed dependencies (20)

### Named in the type

- [Definition 1.3 · Normalized partition function with a free endpoint](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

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
- [Theorem 3.17 · Shift invariance of the disorder law](../results/DirectedPolymer.environmentShift_preserves_iid_law.md) · theorem · `DirectedPolymer.environmentShift_preserves_iid_law` · [map](DirectedPolymer.environmentShift_preserves_iid_law.md)
- [Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · definition · `DirectedPolymer.annealedFreeEnergy` · [map](DirectedPolymer.annealedFreeEnergy.md)
- [Definition 5.20 · Normalized finite-volume free energy](../results/DirectedPolymer.normalizedFiniteFreeEnergy.md) · definition · `DirectedPolymer.normalizedFiniteFreeEnergy` · [map](DirectedPolymer.normalizedFiniteFreeEnergy.md)
- [Definition 1.54 · Field of normalized site weights](../results/DirectedPolymer.normalizedGibbsFactor.md) · definition · `DirectedPolymer.normalizedGibbsFactor` · [map](DirectedPolymer.normalizedGibbsFactor.md)
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Theorem 1.12 · Positivity of the point-to-plane partition function](../results/DirectedPolymer.pointToPlanePartitionFunction_pos.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_pos` · [map](DirectedPolymer.pointToPlanePartitionFunction_pos.md)
- [Definition 3.12 · Space and time shifts of the environment](../results/DirectedPolymer.environmentShift.md) · definition · `DirectedPolymer.environmentShift` · [map](DirectedPolymer.environmentShift.md)
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum` · [map](DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)
- [Theorem 3.16 · Translation of normalized partition functions](../results/DirectedPolymer.normalizedPartitionFunctions_environmentShift.md) · theorem · `DirectedPolymer.normalizedPartitionFunctions_environmentShift` · [map](DirectedPolymer.normalizedPartitionFunctions_environmentShift.md)

## Used by (2)

### Free energy and critical points

- [Theorem 5.30 · Almost sure and mean convergence to normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_ae_L1_limit.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_ae_L1_limit` · [map](DirectedPolymer.normalizedFreeEnergy_ae_L1_limit.md)

### Delocalization and removal of a layer

- [Theorem 14.3 · Average endpoint overlap criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap` · [map](DirectedPolymer.normalizedFreeEnergy_neg_iff_pos_liminf_average_endpointOverlap.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
