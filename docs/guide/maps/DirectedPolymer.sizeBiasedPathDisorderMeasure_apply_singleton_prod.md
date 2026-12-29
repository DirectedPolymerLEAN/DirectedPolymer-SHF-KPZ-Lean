# Theorem 7.29 · Joint mass of a path and a disorder event under size bias — dependency map

[Interactive map](DirectedPolymer.sizeBiasedPathDisorderMeasure_apply_singleton_prod.html) · [Dependency data](DirectedPolymer.sizeBiasedPathDisorderMeasure_apply_singleton_prod.json) · [Theorem 7.29 · Joint mass of a path and a disorder event under size bias](../results/DirectedPolymer.sizeBiasedPathDisorderMeasure_apply_singleton_prod.md)

## Using the theorem

```lean
import DirectedPolymer.Spine
#check DirectedPolymer.sizeBiasedPathDisorderMeasure_apply_singleton_prod
```

One import loads the prerequisites. The distinguished reference path is called the spine. Its sites are indexed by the times of arrival, excluding the starting site. Take the prescribed independent inputs for the probabilistic construction.

The joint mass of a fixed path and a measurable disorder event equals the reference path probability times the event’s mass under the tilt along that path. The identity includes paths of probability zero.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Joint mass of a path and a disorder event under size bias” uses “Joint measure of the path and environment under size bias”.

“Joint mass of a path and a disorder event under size bias” uses “Tilting the field along a fixed path”.

“Joint measure of the path and environment under size bias” uses “Unnormalized mass of a path”.

“Joint measure of the path and environment under size bias” uses “Normalized weights throughout the field”.

“Tilting the field along a fixed path” uses “Normalized weights throughout the field”.

“Tilting the field along a fixed path” uses “Product of the arrival weights”.

## All indexed dependencies (10)

### Named in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 7.22 · Joint measure of the path and environment under size bias](../results/DirectedPolymer.sizeBiasedPathDisorderMeasure.md) · definition · `DirectedPolymer.sizeBiasedPathDisorderMeasure` · [map](DirectedPolymer.sizeBiasedPathDisorderMeasure.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 7.26 · Tilting the field along a fixed path](../results/DirectedPolymer.pathTiltedDisorderMeasure.md) · definition · `DirectedPolymer.pathTiltedDisorderMeasure` · [map](DirectedPolymer.pathTiltedDisorderMeasure.md)

### Through terms in the type

- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)
- [Definition 1.54 · Field of normalized site weights](../results/DirectedPolymer.normalizedGibbsFactor.md) · definition · `DirectedPolymer.normalizedGibbsFactor` · [map](DirectedPolymer.normalizedGibbsFactor.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
