# Theorem 1.44 · First meeting and first return of the difference walk — dependency map

[Interactive map](DirectedPolymer.referenceWalkFirstReturnProbability_differenceStepDistribution.html) · [Dependency data](DirectedPolymer.referenceWalkFirstReturnProbability_differenceStepDistribution.json) · [Theorem 1.44 · First meeting and first return of the difference walk](../results/DirectedPolymer.referenceWalkFirstReturnProbability_differenceStepDistribution.md)

## Using the theorem

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.referenceWalkFirstReturnProbability_differenceStepDistribution
```

One import loads the prerequisites. Take independent walks with the same step law. A first return or further meeting is always at a strictly positive time.

Take the difference of the two walks. Its first positive return at time n corresponds to the two walks meeting at time n with exactly one meeting through that time. At n = 0 both first-event probabilities are zero.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“First meeting and first return of the difference walk” uses “First return at a given time”.

“First meeting and first return of the difference walk” uses “Counting meetings after the starting point”.

“First meeting and first return of the difference walk” uses “Difference of two independent increments”.

“First return at a given time” uses “Probability of an increment sequence”.

“First return at a given time” uses “Position at a specified time”.

“Counting meetings after the starting point” uses “Position at a specified time”.

“Difference of two independent increments” uses “Sites in the integer lattice”.

## All indexed dependencies (7)

### Named in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 4.4 · Collision count at positive times](../results/DirectedPolymer.pathCollisionLocalTime.md) · definition · `DirectedPolymer.pathCollisionLocalTime` · [map](DirectedPolymer.pathCollisionLocalTime.md)
- [Definition 2.4 · Increment law of the difference walk](../results/DirectedPolymer.differenceStepDistribution.md) · definition · `DirectedPolymer.differenceStepDistribution` · [map](DirectedPolymer.differenceStepDistribution.md)
- [Definition 1.40 · First return probability at a fixed time](../results/DirectedPolymer.referenceWalkFirstReturnProbability.md) · definition · `DirectedPolymer.referenceWalkFirstReturnProbability` · [map](DirectedPolymer.referenceWalkFirstReturnProbability.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
