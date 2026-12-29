# Theorem 1.39 · Composition of backward polymer transitions — dependency map

[Interactive map](DirectedPolymer.backwardPolymerTransitionProbability_chapmanKolmogorov.html) · [Dependency data](DirectedPolymer.backwardPolymerTransitionProbability_chapmanKolmogorov.json) · [Theorem 1.39 · Composition of backward polymer transitions](../results/DirectedPolymer.backwardPolymerTransitionProbability_chapmanKolmogorov.md)

## Using the theorem

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.backwardPolymerTransitionProbability_chapmanKolmogorov
```

One import loads the prerequisites. Ordered times and positive weights. The relevant path or bridge law must have positive finite mass. Condition only on events of positive probability.

For m ≤ s ≤ t ≤ u, keep the initial point fixed. Sum the products of the transition probabilities from u back to t and from t back to s over the intermediate site. This gives the transition from u back to s. Impossible intermediate sites contribute zero. Equal times are allowed.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Composing backward transitions” uses “The position at one time inside a bridge”.

“Composing backward transitions” uses “Backward transitions”.

“The position at one time inside a bridge” uses “Polymer bridge between two specified sites”.

“Backward transitions” uses “Polymer bridge between two specified sites”.

## All indexed dependencies (10)

### Named in the type

- [Definition 1.32 · Backward polymer transition probabilities](../results/DirectedPolymer.backwardPolymerTransitionProbability.md) · definition · `DirectedPolymer.backwardPolymerTransitionProbability` · [map](DirectedPolymer.backwardPolymerTransitionProbability.md)
- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 6.7 · Polymer bridge between two specified sites](../results/DirectedPolymer.pointToPointPolymerMeasure.md) · definition · `DirectedPolymer.pointToPointPolymerMeasure` · [map](DirectedPolymer.pointToPointPolymerMeasure.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

### Additional ingredients in the proof

- [Theorem 6.14 · One-time marginal of a polymer bridge](../results/DirectedPolymer.pointToPointPolymerMeasure_position.md) · theorem · `DirectedPolymer.pointToPointPolymerMeasure_position` · [map](DirectedPolymer.pointToPointPolymerMeasure_position.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
