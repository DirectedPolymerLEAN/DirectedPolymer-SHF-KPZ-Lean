# Theorem 7.30 · Independence of site variables under a path tilt — dependency map

[Interactive map](DirectedPolymer.pathTiltedDisorderMeasure_spec.html) · [Dependency data](DirectedPolymer.pathTiltedDisorderMeasure_spec.json) · [Theorem 7.30 · Independence of site variables under a path tilt](../results/DirectedPolymer.pathTiltedDisorderMeasure_spec.md)

## Using the theorem

```lean
import DirectedPolymer.Spine
#check DirectedPolymer.pathTiltedDisorderMeasure_spec
```

One import loads the prerequisites. The distinguished reference path is called the spine. Its sites are indexed by the times of arrival, excluding the starting site. Take the prescribed independent inputs for the probabilistic construction.

For independent disorder with common law ν, tilting along a fixed path gives a probability law under which the coordinates stay independent. At each arrival the law is ν tilted by β. Elsewhere it remains ν.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Independence under a fixed path tilt” uses “Tilting the field along a fixed path”.

“Independence under a fixed path tilt” uses “Independence and one-site laws after tilting”.

“Independence under a fixed path tilt” uses “Sites visited by the distinguished path”.

## All indexed dependencies (11)

### Named in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 7.25 · Sites visited by the distinguished path](../results/DirectedPolymer.spineSites.md) · definition · `DirectedPolymer.spineSites` · [map](DirectedPolymer.spineSites.md)
- [Definition 7.26 · Tilting the field along a fixed path](../results/DirectedPolymer.pathTiltedDisorderMeasure.md) · definition · `DirectedPolymer.pathTiltedDisorderMeasure` · [map](DirectedPolymer.pathTiltedDisorderMeasure.md)

### Through terms in the type

- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)
- [Definition 1.54 · Field of normalized site weights](../results/DirectedPolymer.normalizedGibbsFactor.md) · definition · `DirectedPolymer.normalizedGibbsFactor` · [map](DirectedPolymer.normalizedGibbsFactor.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)

### Additional ingredients in the proof

- [Definition 5.4 · Density for a finite exponential tilt](../results/DirectedPolymer.finiteEnvironmentTiltDensity.md) · definition · `DirectedPolymer.finiteEnvironmentTiltDensity` · [map](DirectedPolymer.finiteEnvironmentTiltDensity.md)
- [Theorem 5.7 · Independence and one-site laws after tilting](../results/DirectedPolymer.iIndepFun_and_identDistrib_finite_environment_tilt.md) · theorem · `DirectedPolymer.iIndepFun_and_identDistrib_finite_environment_tilt` · [map](DirectedPolymer.iIndepFun_and_identDistrib_finite_environment_tilt.md)
- [Theorem 5.6 · Probability measure under a finite exponential tilt](../results/DirectedPolymer.finite_environment_tilt_eq_withDensity_and_isProbabilityMeasure.md) · theorem · `DirectedPolymer.finite_environment_tilt_eq_withDensity_and_isProbabilityMeasure` · [map](DirectedPolymer.finite_environment_tilt_eq_withDensity_and_isProbabilityMeasure.md)

## Used by (6)

### Changes of measure and coarse graining

- [Theorem 7.42 · Marginal law under a tilt along a path](../results/DirectedPolymer.identDistrib_block_pathTiltedDisorderMeasure.md) · theorem · `DirectedPolymer.identDistrib_block_pathTiltedDisorderMeasure` · [map](DirectedPolymer.identDistrib_block_pathTiltedDisorderMeasure.md)

### Collision and entropy criteria

- [Theorem 10.7 · Collision criterion for vanishing critical inverse temperatures](../results/DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top.md) · theorem · `DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top` · [map](DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top.md)
- [Theorem 10.1 · Recurrent collisions imply strong disorder for nonconstant disorder and admissible β ≠ 0](../results/DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top.md) · theorem · `DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top` · [map](DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top.md)
- [Theorem 10.6 · Simultaneous vanishing of the two critical inverse temperatures](../results/DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero.md) · theorem · `DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero` · [map](DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero.md)

### Changes of measure and negative free energy

- [Theorem 19.5 · Restricting a path tilt to a finite block](../results/DirectedPolymer.lintegral_pathTiltedDisorderMeasure_eq_lintegral_block_tilt.md) · theorem · `DirectedPolymer.lintegral_pathTiltedDisorderMeasure_eq_lintegral_block_tilt` · [map](DirectedPolymer.lintegral_pathTiltedDisorderMeasure_eq_lintegral_block_tilt.md)
- [Theorem 19.6 · Separating good and exceptional paths under a tilt](../results/DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_le_of_good_paths.md) · theorem · `DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_le_of_good_paths` · [map](DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_le_of_good_paths.md)

## Common internal steps outside the counts

- [Theorem 7.33 · Independence of disjoint blocks along the path](../results/DirectedPolymer.iIndepFun_and_identDistrib_spineBlock.md) · theorem · `DirectedPolymer.iIndepFun_and_identDistrib_spineBlock` · [map](DirectedPolymer.iIndepFun_and_identDistrib_spineBlock.md)
- [Theorem 7.32 · Size-biased field by replacement along the path](../results/DirectedPolymer.sizeBiasedDisorderMeasure_spine_representation.md) · theorem · `DirectedPolymer.sizeBiasedDisorderMeasure_spine_representation` · [map](DirectedPolymer.sizeBiasedDisorderMeasure_spine_representation.md)
- [Theorem 7.31 · Joint law by replacement along the path](../results/DirectedPolymer.sizeBiasedPathDisorderMeasure_spine_representation.md) · theorem · `DirectedPolymer.sizeBiasedPathDisorderMeasure_spine_representation` · [map](DirectedPolymer.sizeBiasedPathDisorderMeasure_spine_representation.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
