# Definition 18.19 · Weighted sum over paths with prescribed arrivals — dependency map

[Interactive map](DirectedPolymer.referenceWalkVisitWeight.html) · [Dependency data](DirectedPolymer.referenceWalkVisitWeight.json) · [Definition 18.19 · Weighted sum over paths with prescribed arrivals](../results/DirectedPolymer.referenceWalkVisitWeight.md)

## Using the definition

```lean
import DirectedPolymer.PolymerChaos.ReferenceWalkVisitWeight
#check DirectedPolymer.referenceWalkVisitWeight
```

One import loads the prerequisites. Fix a reference walk starting from x at time m, a terminal time n ≥ m, a real function g of the endpoint and a finite set of marked times and positions.

Sum the reference probability of each path multiplied by the value of g at its endpoint, retaining only paths that make every prescribed arrival. A mark counts only at an arrival time m < t ≤ n. If any mark lies outside this range, the sum is zero.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Weighted sum over paths with prescribed arrivals” uses “Arrival times and sites of a path”.

“Weighted sum over paths with prescribed arrivals” uses “Probability of an increment sequence”.

“Arrival times and sites of a path” uses “Position at a specified time”.

“Probability of an increment sequence” uses “A finite sequence of increments”.

## All indexed dependencies (5)

### Named in the type

- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Additional ingredients in the construction

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 18.18 · Arrival times and sites of a path](../results/DirectedPolymer.pathArrivalSites.md) · definition · `DirectedPolymer.pathArrivalSites` · [map](DirectedPolymer.pathArrivalSites.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)

## Used by (4)

### Polynomial chaos and the polymer expansion

- [Theorem 18.3 · Second moment at a fixed degree of the polymer expansion](../results/DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment` · [map](DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md)
- [Theorem 18.20 · Support and bound for a visit coefficient](../results/DirectedPolymer.referenceWalkVisitWeight_support_and_bound.md) · theorem · `DirectedPolymer.referenceWalkVisitWeight_support_and_bound` · [map](DirectedPolymer.referenceWalkVisitWeight_support_and_bound.md)
- [Theorem 18.2 · Polynomial chaos expansion of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.md) · theorem · `DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos` · [map](DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.md)
- [Theorem 18.21 · Visit coefficients from transition probabilities and the expected value of an endpoint function](../results/DirectedPolymer.referenceWalkVisitWeight_eq_prod_transition.md) · theorem · `DirectedPolymer.referenceWalkVisitWeight_eq_prod_transition` · [map](DirectedPolymer.referenceWalkVisitWeight_eq_prod_transition.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
