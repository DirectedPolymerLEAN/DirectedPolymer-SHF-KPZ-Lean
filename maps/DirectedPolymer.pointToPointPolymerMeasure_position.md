# Theorem 6.14 · One-time marginal of a polymer bridge — dependency map

[Interactive map](DirectedPolymer.pointToPointPolymerMeasure_position.html) · [Dependency data](DirectedPolymer.pointToPointPolymerMeasure_position.json) · [Theorem 6.14 · One-time marginal of a polymer bridge](../results/DirectedPolymer.pointToPointPolymerMeasure_position.md)

## Using the theorem

```lean
import DirectedPolymer.LocalizationAndBridges
#check DirectedPolymer.pointToPointPolymerMeasure_position
```

One import loads the prerequisites. Keep fixed positive weights and ordered times. For each path probability use the positive finite normalizer for that terminal condition. Conditioning requires a positive-probability event.

The position law inside a bridge is the product of two point-to-point partition functions divided by the original one. Only the full bridge normalizer must be positive and finite.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“The position at one time inside a bridge” uses “Polymer bridge between two specified sites”.

“Polymer bridge between two specified sites” uses “Partition function with a fixed endpoint”.

## All indexed dependencies (8)

### Named in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 6.7 · Polymer bridge between two specified sites](../results/DirectedPolymer.pointToPointPolymerMeasure.md) · definition · `DirectedPolymer.pointToPointPolymerMeasure` · [map](DirectedPolymer.pointToPointPolymerMeasure.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Through terms in the type

- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

## Used by (2)

### Paths and partition functions

- [Theorem 1.39 · Composition of backward polymer transitions](../results/DirectedPolymer.backwardPolymerTransitionProbability_chapmanKolmogorov.md) · theorem · `DirectedPolymer.backwardPolymerTransitionProbability_chapmanKolmogorov` · [map](DirectedPolymer.backwardPolymerTransitionProbability_chapmanKolmogorov.md)
- [Theorem 1.37 · One-step backward polymer transition](../results/DirectedPolymer.backwardPolymerTransitionProbability_one_step.md) · theorem · `DirectedPolymer.backwardPolymerTransitionProbability_one_step` · [map](DirectedPolymer.backwardPolymerTransitionProbability_one_step.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
