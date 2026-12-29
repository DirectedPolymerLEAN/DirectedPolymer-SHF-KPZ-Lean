# Definition 1.32 · Backward polymer transition probabilities — dependency map

[Interactive map](DirectedPolymer.backwardPolymerTransitionProbability.html) · [Dependency data](DirectedPolymer.backwardPolymerTransitionProbability.json) · [Definition 1.32 · Backward polymer transition probabilities](../results/DirectedPolymer.backwardPolymerTransitionProbability.md)

## Using the definition

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.backwardPolymerTransitionProbability
```

One import loads the prerequisites. Ordered times and positive weights. The relevant path or bridge law must have positive finite mass. Condition only on events of positive probability.

Fix the initial point (m,x). To go back from z at time u to time s, where m ≤ s ≤ u, take the position law at s under the bridge from (m,x) to (u,z). This describes the past without specifying the later endpoint.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Backward transitions” uses “Polymer bridge between two specified sites”.

“Polymer bridge between two specified sites” uses “Partition function with a fixed endpoint”.

## All indexed dependencies (8)

### Named in the type

- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

### Additional ingredients in the construction

- [Definition 6.7 · Polymer bridge between two specified sites](../results/DirectedPolymer.pointToPointPolymerMeasure.md) · definition · `DirectedPolymer.pointToPointPolymerMeasure` · [map](DirectedPolymer.pointToPointPolymerMeasure.md)

## Used by (2)

### Paths and partition functions

- [Theorem 1.39 · Composition of backward polymer transitions](../results/DirectedPolymer.backwardPolymerTransitionProbability_chapmanKolmogorov.md) · theorem · `DirectedPolymer.backwardPolymerTransitionProbability_chapmanKolmogorov` · [map](DirectedPolymer.backwardPolymerTransitionProbability_chapmanKolmogorov.md)
- [Theorem 1.37 · One-step backward polymer transition](../results/DirectedPolymer.backwardPolymerTransitionProbability_one_step.md) · theorem · `DirectedPolymer.backwardPolymerTransitionProbability_one_step` · [map](DirectedPolymer.backwardPolymerTransitionProbability_one_step.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
