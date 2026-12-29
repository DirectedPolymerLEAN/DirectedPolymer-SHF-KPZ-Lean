# Theorem 18.21 · Visit coefficients from transition probabilities and the expected value of an endpoint function — dependency map

[Interactive map](DirectedPolymer.referenceWalkVisitWeight_eq_prod_transition.html) · [Dependency data](DirectedPolymer.referenceWalkVisitWeight_eq_prod_transition.json) · [Theorem 18.21 · Visit coefficients from transition probabilities and the expected value of an endpoint function](../results/DirectedPolymer.referenceWalkVisitWeight_eq_prod_transition.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.PolymerChaos.PC4_2
#check DirectedPolymer.referenceWalkVisitWeight_eq_prod_transition
```

One import loads the prerequisites. Assume that g is integrable under the law of the endpoint at time n of the reference walk starting from x at time m. Start at (t₀,z₀) = (m,x). For k ≥ 1 take marked arrivals (t_j,z_j) with m < t₁ < ⋯ < t_k ≤ n. The case k = 0 is also allowed.

For each 1 ≤ j ≤ k, take the probability of going from z_{j−1} to z_j in t_j − t_{j−1} steps. Multiply these probabilities, including the transition from the starting site to the first mark. If the product is zero, the visit coefficient is zero. Otherwise g is integrable under the endpoint law of the walk started at (t_k,z_k). The coefficient is the product times the expectation of g at time n under that law. With no marks the product is one and the walk starts at (m,x).

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Visit coefficients from transition probabilities and the expected value of an endpoint function” uses “Weighted sum over paths with prescribed arrivals”.

“Visit coefficients from transition probabilities and the expected value of an endpoint function” uses “Transition probability of the reference walk”.

“Weighted sum over paths with prescribed arrivals” uses “Arrival times and sites of a path”.

“Weighted sum over paths with prescribed arrivals” uses “Probability of an increment sequence”.

“Transition probability of the reference walk” uses “Probability of an increment sequence”.

“Transition probability of the reference walk” uses “Position at a specified time”.

## All indexed dependencies (7)

### Named in the type

- [Definition 18.19 · Weighted sum over paths with prescribed arrivals](../results/DirectedPolymer.referenceWalkVisitWeight.md) · definition · `DirectedPolymer.referenceWalkVisitWeight` · [map](DirectedPolymer.referenceWalkVisitWeight.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 1.56 · Transition probability of the reference walk](../results/DirectedPolymer.referenceWalkTransitionProbability.md) · definition · `DirectedPolymer.referenceWalkTransitionProbability` · [map](DirectedPolymer.referenceWalkTransitionProbability.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 18.18 · Arrival times and sites of a path](../results/DirectedPolymer.pathArrivalSites.md) · definition · `DirectedPolymer.pathArrivalSites` · [map](DirectedPolymer.pathArrivalSites.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
