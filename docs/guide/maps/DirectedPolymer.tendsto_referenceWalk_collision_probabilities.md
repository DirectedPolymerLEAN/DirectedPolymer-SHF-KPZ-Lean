# Theorem 1.47 · Limiting tail probabilities for the number of meetings — dependency map

[Interactive map](DirectedPolymer.tendsto_referenceWalk_collision_probabilities.html) · [Dependency data](DirectedPolymer.tendsto_referenceWalk_collision_probabilities.json) · [Theorem 1.47 · Limiting tail probabilities for the number of meetings](../results/DirectedPolymer.tendsto_referenceWalk_collision_probabilities.md)

## Using the theorem

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.tendsto_referenceWalk_collision_probabilities
```

One import loads the prerequisites. Both walks start at the origin. Write π(p) for the probability of another meeting at a strictly positive time.

Fix the step law p and an integer k ≥ 0. As the duration grows, the probability of at least k meetings tends to π(p)ᵏ. The probability of exactly k tends to (1 − π(p))π(p)ᵏ. These limits include π(p) = 1.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Limits of probabilities for a fixed number of meetings” shares an internal proof step with “Ever meeting and ever returning”. The public counterpart is outside the dependency count.

“Limits of probabilities for a fixed number of meetings” uses “Probability of a further meeting”.

“Limits of probabilities for a fixed number of meetings” uses “Probability of ever returning”.

“Probability of a further meeting” uses “Counting meetings after the starting point”.

## All indexed dependencies (10)

### Named in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 4.4 · Collision count at positive times](../results/DirectedPolymer.pathCollisionLocalTime.md) · definition · `DirectedPolymer.pathCollisionLocalTime` · [map](DirectedPolymer.pathCollisionLocalTime.md)
- [Definition 1.42 · Probability that two walks meet again](../results/DirectedPolymer.referenceWalkMeetingProbability.md) · definition · `DirectedPolymer.referenceWalkMeetingProbability` · [map](DirectedPolymer.referenceWalkMeetingProbability.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Through terms in the type

- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)

### Additional ingredients in the proof

- [Definition 2.4 · Increment law of the difference walk](../results/DirectedPolymer.differenceStepDistribution.md) · definition · `DirectedPolymer.differenceStepDistribution` · [map](DirectedPolymer.differenceStepDistribution.md)
- [Definition 1.40 · First return probability at a fixed time](../results/DirectedPolymer.referenceWalkFirstReturnProbability.md) · definition · `DirectedPolymer.referenceWalkFirstReturnProbability` · [map](DirectedPolymer.referenceWalkFirstReturnProbability.md)
- [Definition 1.41 · Probability of return to the origin](../results/DirectedPolymer.referenceWalkReturnProbability.md) · definition · `DirectedPolymer.referenceWalkReturnProbability` · [map](DirectedPolymer.referenceWalkReturnProbability.md)
- [Definition 1.56 · Transition probability of the reference walk](../results/DirectedPolymer.referenceWalkTransitionProbability.md) · definition · `DirectedPolymer.referenceWalkTransitionProbability` · [map](DirectedPolymer.referenceWalkTransitionProbability.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 1.45 · Meeting probability via the difference walk](../results/DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability.md) · theorem · `DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability` · [map](DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability.md)
- [Theorem 1.48 · Distribution of the total number of meetings](../results/DirectedPolymer.referenceWalk_total_collisions_geometric.md) · theorem · `DirectedPolymer.referenceWalk_total_collisions_geometric` · [map](DirectedPolymer.referenceWalk_total_collisions_geometric.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
