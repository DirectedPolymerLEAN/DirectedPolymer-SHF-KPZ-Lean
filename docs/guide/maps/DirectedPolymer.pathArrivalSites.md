# Definition 18.18 · Arrival times and sites of a path — dependency map

[Interactive map](DirectedPolymer.pathArrivalSites.html) · [Dependency data](DirectedPolymer.pathArrivalSites.json) · [Definition 18.18 · Arrival times and sites of a path](../results/DirectedPolymer.pathArrivalSites.md)

## Using the definition

```lean
import DirectedPolymer.PolymerChaos.PathArrivalSites
#check DirectedPolymer.pathArrivalSites
```

One import loads the prerequisites. Fix the time interval, the starting site and the increments. Neither a probability law nor a function is required.

Collect the pairs consisting of an arrival time and the position of the path at that time, for m < time ≤ n.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Arrival times and sites of a path” uses “Position at a specified time”.

“Position at a specified time” uses “A finite sequence of increments”.

## All indexed dependencies (3)

### Named in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Additional ingredients in the construction

- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)

## Used by (8)

### Collision and entropy criteria

- [Theorem 10.7 · Collision criterion for vanishing critical inverse temperatures](../results/DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top.md) · theorem · `DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top` · [map](DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top.md)
- [Theorem 10.1 · Recurrent collisions imply strong disorder for nonconstant disorder and admissible β ≠ 0](../results/DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top.md) · theorem · `DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top` · [map](DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top.md)
- [Theorem 10.6 · Simultaneous vanishing of the two critical inverse temperatures](../results/DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero.md) · theorem · `DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero` · [map](DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero.md)

### Polynomial chaos and the polymer expansion

- [Definition 18.19 · Weighted sum over paths with prescribed arrivals](../results/DirectedPolymer.referenceWalkVisitWeight.md) · definition · `DirectedPolymer.referenceWalkVisitWeight` · [map](DirectedPolymer.referenceWalkVisitWeight.md)
- [Theorem 18.3 · Second moment at a fixed degree of the polymer expansion](../results/DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment` · [map](DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md)
- [Theorem 18.20 · Support and bound for a visit coefficient](../results/DirectedPolymer.referenceWalkVisitWeight_support_and_bound.md) · theorem · `DirectedPolymer.referenceWalkVisitWeight_support_and_bound` · [map](DirectedPolymer.referenceWalkVisitWeight_support_and_bound.md)
- [Theorem 18.2 · Polynomial chaos expansion of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.md) · theorem · `DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos` · [map](DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.md)
- [Theorem 18.21 · Visit coefficients from transition probabilities and the expected value of an endpoint function](../results/DirectedPolymer.referenceWalkVisitWeight_eq_prod_transition.md) · theorem · `DirectedPolymer.referenceWalkVisitWeight_eq_prod_transition` · [map](DirectedPolymer.referenceWalkVisitWeight_eq_prod_transition.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
