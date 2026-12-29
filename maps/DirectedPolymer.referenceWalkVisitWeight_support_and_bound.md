# Theorem 18.20 · Support and bound for a visit coefficient — dependency map

[Interactive map](DirectedPolymer.referenceWalkVisitWeight_support_and_bound.html) · [Dependency data](DirectedPolymer.referenceWalkVisitWeight_support_and_bound.json) · [Theorem 18.20 · Support and bound for a visit coefficient](../results/DirectedPolymer.referenceWalkVisitWeight_support_and_bound.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.PolymerChaos.PC4_1
#check DirectedPolymer.referenceWalkVisitWeight_support_and_bound
```

One import loads the prerequisites. Assume that g is integrable under the law of the endpoint at time n of the reference walk starting from x at time m.

The absolute value of the visit coefficient is at most the reference walk expectation of the absolute value of g at the endpoint. A nonzero coefficient requires distinct marked arrival times, all satisfying m < t ≤ n. Each path has exactly n − m arrival times.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Support and size of a visit coefficient” uses “Weighted sum over paths with prescribed arrivals”.

“Support and size of a visit coefficient” uses “Transition probability of the reference walk”.

“Weighted sum over paths with prescribed arrivals” uses “Arrival times and sites of a path”.

“Weighted sum over paths with prescribed arrivals” uses “Probability of an increment sequence”.

“Transition probability of the reference walk” uses “Probability of an increment sequence”.

“Transition probability of the reference walk” uses “Position at a specified time”.

## All indexed dependencies (7)

### Named in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 18.18 · Arrival times and sites of a path](../results/DirectedPolymer.pathArrivalSites.md) · definition · `DirectedPolymer.pathArrivalSites` · [map](DirectedPolymer.pathArrivalSites.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 18.19 · Weighted sum over paths with prescribed arrivals](../results/DirectedPolymer.referenceWalkVisitWeight.md) · definition · `DirectedPolymer.referenceWalkVisitWeight` · [map](DirectedPolymer.referenceWalkVisitWeight.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 1.56 · Transition probability of the reference walk](../results/DirectedPolymer.referenceWalkTransitionProbability.md) · definition · `DirectedPolymer.referenceWalkTransitionProbability` · [map](DirectedPolymer.referenceWalkTransitionProbability.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
