# Theorem 1.48 · Distribution of the total number of meetings — dependency map

[Interactive map](DirectedPolymer.referenceWalk_total_collisions_geometric.html) · [Dependency data](DirectedPolymer.referenceWalk_total_collisions_geometric.json) · [Theorem 1.48 · Distribution of the total number of meetings](../results/DirectedPolymer.referenceWalk_total_collisions_geometric.md)

## Using the theorem

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.referenceWalk_total_collisions_geometric
```

One import loads the prerequisites. Both walks start at the origin. Write π(p) for the probability of another meeting at a strictly positive time.

For two independent sequences of independent steps of law p, the total count is measurable. For every integer k ≥ 0 the probability of at least k meetings is π(p)ᵏ. If π(p) < 1 the count has the geometric law on the nonnegative integers with probability (1 − π(p))π(p)ᵏ at k. If π(p) = 1 the count is infinite almost surely.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“The distribution of the total number of meetings” shares an internal proof step with “Limits of probabilities for a fixed number of meetings”. The public counterpart is outside the dependency count.

“The distribution of the total number of meetings” shares an internal proof step with “Ever meeting and ever returning”. The public counterpart is outside the dependency count.

“The distribution of the total number of meetings” uses “Probability of a further meeting”.

The internal step shared with “Limits of probabilities for a fixed number of meetings” uses “Probability of ever returning”.

“Probability of a further meeting” uses “Counting meetings after the starting point”.

The internal step shared with “Ever meeting and ever returning” uses “Probability of ever returning”.

## All indexed dependencies (10)

### Named in the type

- [Definition 4.4 · Collision count at positive times](../results/DirectedPolymer.pathCollisionLocalTime.md) · definition · `DirectedPolymer.pathCollisionLocalTime` · [map](DirectedPolymer.pathCollisionLocalTime.md)
- [Definition 1.42 · Probability that two walks meet again](../results/DirectedPolymer.referenceWalkMeetingProbability.md) · definition · `DirectedPolymer.referenceWalkMeetingProbability` · [map](DirectedPolymer.referenceWalkMeetingProbability.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)

### Additional ingredients in the proof

- [Definition 2.4 · Increment law of the difference walk](../results/DirectedPolymer.differenceStepDistribution.md) · definition · `DirectedPolymer.differenceStepDistribution` · [map](DirectedPolymer.differenceStepDistribution.md)
- [Definition 1.40 · First return probability at a fixed time](../results/DirectedPolymer.referenceWalkFirstReturnProbability.md) · definition · `DirectedPolymer.referenceWalkFirstReturnProbability` · [map](DirectedPolymer.referenceWalkFirstReturnProbability.md)
- [Definition 1.41 · Probability of return to the origin](../results/DirectedPolymer.referenceWalkReturnProbability.md) · definition · `DirectedPolymer.referenceWalkReturnProbability` · [map](DirectedPolymer.referenceWalkReturnProbability.md)
- [Definition 1.56 · Transition probability of the reference walk](../results/DirectedPolymer.referenceWalkTransitionProbability.md) · definition · `DirectedPolymer.referenceWalkTransitionProbability` · [map](DirectedPolymer.referenceWalkTransitionProbability.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 1.45 · Meeting probability via the difference walk](../results/DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability.md) · theorem · `DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability` · [map](DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability.md)
- [Theorem 1.47 · Limiting tail probabilities for the number of meetings](../results/DirectedPolymer.tendsto_referenceWalk_collision_probabilities.md) · theorem · `DirectedPolymer.tendsto_referenceWalk_collision_probabilities` · [map](DirectedPolymer.tendsto_referenceWalk_collision_probabilities.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
