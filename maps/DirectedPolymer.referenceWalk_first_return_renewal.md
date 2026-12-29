# Theorem 1.43 · First return decomposition — dependency map

[Interactive map](DirectedPolymer.referenceWalk_first_return_renewal.html) · [Dependency data](DirectedPolymer.referenceWalk_first_return_renewal.json) · [Theorem 1.43 · First return decomposition](../results/DirectedPolymer.referenceWalk_first_return_renewal.md)

## Using the theorem

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.referenceWalk_first_return_renewal
```

One import loads the prerequisites. Take independent walks with the same step law. A first return or further meeting is always at a strictly positive time.

The probability of ever returning is at most one. For a return at time n + 1, sum over possible first returns at times 1 through n + 1. Multiply each first return probability by the probability of a return after the remaining number of steps, using one for zero remaining steps.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“The first-return decomposition” uses “Probability of ever returning”.

“The first-return decomposition” uses “Transition probability of the reference walk”.

“Probability of ever returning” uses “First return at a given time”.

“Transition probability of the reference walk” uses “Position at a specified time”.

## All indexed dependencies (7)

### Named in the type

- [Definition 1.40 · First return probability at a fixed time](../results/DirectedPolymer.referenceWalkFirstReturnProbability.md) · definition · `DirectedPolymer.referenceWalkFirstReturnProbability` · [map](DirectedPolymer.referenceWalkFirstReturnProbability.md)
- [Definition 1.41 · Probability of return to the origin](../results/DirectedPolymer.referenceWalkReturnProbability.md) · definition · `DirectedPolymer.referenceWalkReturnProbability` · [map](DirectedPolymer.referenceWalkReturnProbability.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 1.56 · Transition probability of the reference walk](../results/DirectedPolymer.referenceWalkTransitionProbability.md) · definition · `DirectedPolymer.referenceWalkTransitionProbability` · [map](DirectedPolymer.referenceWalkTransitionProbability.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 1.45 · Meeting probability via the difference walk](../results/DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability.md) · theorem · `DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability` · [map](DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability.md)
- [Theorem 1.46 · Meeting probability for simple symmetric walks](../results/DirectedPolymer.referenceWalkMeetingProbability_simpleSymmetric_eq_return_probability.md) · theorem · `DirectedPolymer.referenceWalkMeetingProbability_simpleSymmetric_eq_return_probability` · [map](DirectedPolymer.referenceWalkMeetingProbability_simpleSymmetric_eq_return_probability.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
