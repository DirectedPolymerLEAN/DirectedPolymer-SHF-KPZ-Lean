# Definition 6.8 · Increments of a path segment — dependency map

[Interactive map](DirectedPolymer.pathSegmentIncrements.html) · [Dependency data](DirectedPolymer.pathSegmentIncrements.json) · [Definition 6.8 · Increments of a path segment](../results/DirectedPolymer.pathSegmentIncrements.md)

## Using the definition

```lean
import DirectedPolymer.LocalizationAndBridges
#check DirectedPolymer.pathSegmentIncrements
```

One import loads the prerequisites. Use a sequence of increments from m to n and times m ≤ s ≤ u ≤ n.

The segment from time s to time u consists of the increments after s through u. The interval may have length zero.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Increments of a segment” uses “A finite sequence of increments”.

“A finite sequence of increments” uses “Sites in the integer lattice”.

## All indexed dependencies (2)

### Named in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)

### Through terms in the type

- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

## Used by (6)

### Paths and partition functions

- [Theorem 1.33 · Forward Markov property of the polymer](../results/DirectedPolymer.polymerMeasure_future_given_past.md) · theorem · `DirectedPolymer.polymerMeasure_future_given_past` · [map](DirectedPolymer.polymerMeasure_future_given_past.md)
- [Theorem 1.34 · Backward Markov property of the polymer](../results/DirectedPolymer.polymerMeasure_past_given_future.md) · theorem · `DirectedPolymer.polymerMeasure_past_given_future` · [map](DirectedPolymer.polymerMeasure_past_given_future.md)

### Visits and overlap

- [Theorem 6.15 · Two-time marginal of a polymer with a free endpoint](../results/DirectedPolymer.polymerMeasure_two_positions.md) · theorem · `DirectedPolymer.polymerMeasure_two_positions` · [map](DirectedPolymer.polymerMeasure_two_positions.md)
- [Theorem 6.18 · Bridge law of a segment given the exterior](../results/DirectedPolymer.pathSegmentIncrements_given_exterior.md) · theorem · `DirectedPolymer.pathSegmentIncrements_given_exterior` · [map](DirectedPolymer.pathSegmentIncrements_given_exterior.md)
- [Theorem 6.17 · Conditional independence of three bridge segments](../results/DirectedPolymer.pointToPointPolymerMeasure_filter_two_positions.md) · theorem · `DirectedPolymer.pointToPointPolymerMeasure_filter_two_positions` · [map](DirectedPolymer.pointToPointPolymerMeasure_filter_two_positions.md)
- [Theorem 6.16 · Conditional independence of three polymer segments](../results/DirectedPolymer.polymerMeasure_filter_two_positions.md) · theorem · `DirectedPolymer.polymerMeasure_filter_two_positions` · [map](DirectedPolymer.polymerMeasure_filter_two_positions.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
