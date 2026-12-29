# Theorem 19.5 · Restricting a path tilt to a finite block — dependency map

[Interactive map](DirectedPolymer.lintegral_pathTiltedDisorderMeasure_eq_lintegral_block_tilt.html) · [Dependency data](DirectedPolymer.lintegral_pathTiltedDisorderMeasure_eq_lintegral_block_tilt.json) · [Theorem 19.5 · Restricting a path tilt to a finite block](../results/DirectedPolymer.lintegral_pathTiltedDisorderMeasure_eq_lintegral_block_tilt.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.PathTiltAndSingleCell.BlockRestriction
#check DirectedPolymer.lintegral_pathTiltedDisorderMeasure_eq_lintegral_block_tilt
```

One import loads the prerequisites. Use independent coordinates of common law ν, admissible β, and a nonnegative measurable function of the disorder in the specified finite block.

For any nonnegative measurable function of finitely many disorder coordinates, its integral under the full path tilt equals its integral under the tilt on the observed arrivals alone.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Restricting a path tilt to a finite block” uses “Observing part of a tilt along a path”.

“Observing part of a tilt along a path” uses “Independence under a fixed path tilt”.

## All indexed dependencies (13)

### Named in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 5.4 · Density for a finite exponential tilt](../results/DirectedPolymer.finiteEnvironmentTiltDensity.md) · definition · `DirectedPolymer.finiteEnvironmentTiltDensity` · [map](DirectedPolymer.finiteEnvironmentTiltDensity.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 7.25 · Sites visited by the distinguished path](../results/DirectedPolymer.spineSites.md) · definition · `DirectedPolymer.spineSites` · [map](DirectedPolymer.spineSites.md)
- [Definition 7.26 · Tilting the field along a fixed path](../results/DirectedPolymer.pathTiltedDisorderMeasure.md) · definition · `DirectedPolymer.pathTiltedDisorderMeasure` · [map](DirectedPolymer.pathTiltedDisorderMeasure.md)

### Through terms in the type

- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)
- [Definition 1.54 · Field of normalized site weights](../results/DirectedPolymer.normalizedGibbsFactor.md) · definition · `DirectedPolymer.normalizedGibbsFactor` · [map](DirectedPolymer.normalizedGibbsFactor.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)

### Additional ingredients in the proof

- [Theorem 5.7 · Independence and one-site laws after tilting](../results/DirectedPolymer.iIndepFun_and_identDistrib_finite_environment_tilt.md) · theorem · `DirectedPolymer.iIndepFun_and_identDistrib_finite_environment_tilt` · [map](DirectedPolymer.iIndepFun_and_identDistrib_finite_environment_tilt.md)
- [Theorem 7.30 · Independence of site variables under a path tilt](../results/DirectedPolymer.pathTiltedDisorderMeasure_spec.md) · theorem · `DirectedPolymer.pathTiltedDisorderMeasure_spec` · [map](DirectedPolymer.pathTiltedDisorderMeasure_spec.md)
- [Theorem 7.42 · Marginal law under a tilt along a path](../results/DirectedPolymer.identDistrib_block_pathTiltedDisorderMeasure.md) · theorem · `DirectedPolymer.identDistrib_block_pathTiltedDisorderMeasure` · [map](DirectedPolymer.identDistrib_block_pathTiltedDisorderMeasure.md)
- [Theorem 5.6 · Probability measure under a finite exponential tilt](../results/DirectedPolymer.finite_environment_tilt_eq_withDensity_and_isProbabilityMeasure.md) · theorem · `DirectedPolymer.finite_environment_tilt_eq_withDensity_and_isProbabilityMeasure` · [map](DirectedPolymer.finite_environment_tilt_eq_withDensity_and_isProbabilityMeasure.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
