# Theorem 5.37 · Variation of finite-volume normalized free energy — dependency map

[Interactive map](DirectedPolymer.normalizedFiniteFreeEnergy_sub_bounds.html) · [Dependency data](DirectedPolymer.normalizedFiniteFreeEnergy_sub_bounds.json) · [Theorem 5.37 · Variation of finite-volume normalized free energy](../results/DirectedPolymer.normalizedFiniteFreeEnergy_sub_bounds.md)

## Using the theorem

```lean
import DirectedPolymer.FreeEnergyAndL2
#check DirectedPolymer.normalizedFiniteFreeEnergy_sub_bounds
```

One import loads the prerequisites. For integrable disorder put Fₙ = E[log Wₙ]/n and fₙ = Fₙ + λ for n ≥ 1. Write F and f for the corresponding limits.

Assume integrable disorder, 0 ≤ a ≤ b and a finite exponential moment at b. For every N ≥ 1 and starting site, the decrease F_(N)(a) − F_(N)(b) lies between zero and λ(b) − λ(a) − (b − a)E[ω]. The bound is independent of N.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Variation of finite-volume normalized free energy” shares an internal proof step with “Convexity of finite-volume free energy before normalization”. The public counterpart is outside the dependency count.

“Variation of finite-volume normalized free energy” uses “Bounds on finite-volume free energy”.

“Variation of finite-volume normalized free energy” uses “Centering removes the normalization”.

The internal step shared with “Convexity of finite-volume free energy before normalization” uses “Normalized free energy at finite duration”.

“Bounds on finite-volume free energy” uses “Positivity with a free endpoint”.

“Centering removes the normalization” uses “Positivity and integrability of the logarithm”.

## All indexed dependencies (24)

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
- [Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · definition · `DirectedPolymer.annealedFreeEnergy` · [map](DirectedPolymer.annealedFreeEnergy.md)
- [Theorem 5.23 · Bounds on normalized finite-volume free energy](../results/DirectedPolymer.normalizedFiniteFreeEnergy_bounds.md) · theorem · `DirectedPolymer.normalizedFiniteFreeEnergy_bounds` · [map](DirectedPolymer.normalizedFiniteFreeEnergy_bounds.md)
- [Theorem 4.23 · Centered log partition function under normalization](../results/DirectedPolymer.log_pointToPlanePartitionFunction_centered_eq_normalized.md) · theorem · `DirectedPolymer.log_pointToPlanePartitionFunction_centered_eq_normalized` · [map](DirectedPolymer.log_pointToPlanePartitionFunction_centered_eq_normalized.md)
- [Theorem 5.29 · Finite-volume free energy independent of starting site and probability space](../results/DirectedPolymer.normalizedFiniteFreeEnergy_eq_of_iid_laws.md) · theorem · `DirectedPolymer.normalizedFiniteFreeEnergy_eq_of_iid_laws` · [map](DirectedPolymer.normalizedFiniteFreeEnergy_eq_of_iid_laws.md)
- [Definition 1.54 · Field of normalized site weights](../results/DirectedPolymer.normalizedGibbsFactor.md) · definition · `DirectedPolymer.normalizedGibbsFactor` · [map](DirectedPolymer.normalizedGibbsFactor.md)
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Theorem 5.22 · Positivity and log integrability of the partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_pos_finite_and_integrable_log.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_pos_finite_and_integrable_log` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_pos_finite_and_integrable_log.md)
- [Theorem 1.12 · Positivity of the point-to-plane partition function](../results/DirectedPolymer.pointToPlanePartitionFunction_pos.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_pos` · [map](DirectedPolymer.pointToPlanePartitionFunction_pos.md)
- [Definition 3.12 · Space and time shifts of the environment](../results/DirectedPolymer.environmentShift.md) · definition · `DirectedPolymer.environmentShift` · [map](DirectedPolymer.environmentShift.md)
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum` · [map](DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)
- [Theorem 3.16 · Translation of normalized partition functions](../results/DirectedPolymer.normalizedPartitionFunctions_environmentShift.md) · theorem · `DirectedPolymer.normalizedPartitionFunctions_environmentShift` · [map](DirectedPolymer.normalizedPartitionFunctions_environmentShift.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 5.35 · Convexity of finite-volume free energy before normalization](../results/DirectedPolymer.finiteFreeEnergy_convex.md) · theorem · `DirectedPolymer.finiteFreeEnergy_convex` · [map](DirectedPolymer.finiteFreeEnergy_convex.md)
- [Theorem 5.39 · Continuity and uniform convergence of free energies](../results/DirectedPolymer.freeEnergy_continuous_and_tendstoUniformly.md) · theorem · `DirectedPolymer.freeEnergy_continuous_and_tendstoUniformly` · [map](DirectedPolymer.freeEnergy_continuous_and_tendstoUniformly.md)
- [Theorem 5.38 · Variation of limiting normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_sub_bounds.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_sub_bounds` · [map](DirectedPolymer.normalizedFreeEnergy_sub_bounds.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
