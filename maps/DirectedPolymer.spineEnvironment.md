# Definition 7.27 · Replacing the field along the distinguished path — dependency map

[Interactive map](DirectedPolymer.spineEnvironment.html) · [Dependency data](DirectedPolymer.spineEnvironment.json) · [Definition 7.27 · Replacing the field along the distinguished path](../results/DirectedPolymer.spineEnvironment.md)

## Using the definition

```lean
import DirectedPolymer.Spine
#check DirectedPolymer.spineEnvironment
```

One import loads the prerequisites. The distinguished reference path is called the spine. Its sites are indexed by the times of arrival, excluding the starting site. Take the prescribed independent inputs for the probabilistic construction.

Replace the disorder at each arrival of the distinguished path by the value of a second sequence at that time. Leave every other coordinate unchanged. This defines the replacement for arbitrary input values.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Replacing the field along the distinguished path” uses “Sites visited by the distinguished path”.

“Sites visited by the distinguished path” uses “Position at a specified time”.

## All indexed dependencies (4)

### Named in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Additional ingredients in the construction

- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 7.25 · Sites visited by the distinguished path](../results/DirectedPolymer.spineSites.md) · definition · `DirectedPolymer.spineSites` · [map](DirectedPolymer.spineSites.md)

## Used by (3)

### Changes of measure and coarse graining

- [Theorem 7.32 · Size-biased field by replacement along the path](../results/DirectedPolymer.sizeBiasedDisorderMeasure_spine_representation.md) · theorem · `DirectedPolymer.sizeBiasedDisorderMeasure_spine_representation` · [map](DirectedPolymer.sizeBiasedDisorderMeasure_spine_representation.md)
- [Theorem 7.31 · Joint law by replacement along the path](../results/DirectedPolymer.sizeBiasedPathDisorderMeasure_spine_representation.md) · theorem · `DirectedPolymer.sizeBiasedPathDisorderMeasure_spine_representation` · [map](DirectedPolymer.sizeBiasedPathDisorderMeasure_spine_representation.md)

### Collision and entropy criteria

- [Theorem 10.2 · Entropy criterion for strong disorder](../results/DirectedPolymer.strongDisorder_of_incrementEntropy_lt_klDiv.md) · theorem · `DirectedPolymer.strongDisorder_of_incrementEntropy_lt_klDiv` · [map](DirectedPolymer.strongDisorder_of_incrementEntropy_lt_klDiv.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
