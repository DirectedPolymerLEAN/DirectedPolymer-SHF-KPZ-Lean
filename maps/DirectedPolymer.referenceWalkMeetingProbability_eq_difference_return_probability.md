# Theorem 1.45 · Meeting probability via the difference walk — dependency map

[Interactive map](DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability.html) · [Dependency data](DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability.json) · [Theorem 1.45 · Meeting probability via the difference walk](../results/DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability.md)

## Using the theorem

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability
```

One import loads the prerequisites. Take independent walks with the same step law. A first return or further meeting is always at a strictly positive time.

The probability π(p) of a further meeting equals the probability that the difference walk ever returns after time zero. It lies in (0,1]. It is positive because both walks can take the same first step of positive probability.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Ever meeting and ever returning” shares an internal proof step with “The first-return decomposition”. The public counterpart is outside the dependency count.

“Ever meeting and ever returning” uses “Probability of a further meeting”.

“Ever meeting and ever returning” uses “Probability of ever returning”.

## All indexed dependencies (10)

### Named in the type

- [Definition 2.4 · Increment law of the difference walk](../results/DirectedPolymer.differenceStepDistribution.md) · definition · `DirectedPolymer.differenceStepDistribution` · [map](DirectedPolymer.differenceStepDistribution.md)
- [Definition 1.42 · Probability that two walks meet again](../results/DirectedPolymer.referenceWalkMeetingProbability.md) · definition · `DirectedPolymer.referenceWalkMeetingProbability` · [map](DirectedPolymer.referenceWalkMeetingProbability.md)
- [Definition 1.41 · Probability of return to the origin](../results/DirectedPolymer.referenceWalkReturnProbability.md) · definition · `DirectedPolymer.referenceWalkReturnProbability` · [map](DirectedPolymer.referenceWalkReturnProbability.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 4.4 · Collision count at positive times](../results/DirectedPolymer.pathCollisionLocalTime.md) · definition · `DirectedPolymer.pathCollisionLocalTime` · [map](DirectedPolymer.pathCollisionLocalTime.md)
- [Definition 1.40 · First return probability at a fixed time](../results/DirectedPolymer.referenceWalkFirstReturnProbability.md) · definition · `DirectedPolymer.referenceWalkFirstReturnProbability` · [map](DirectedPolymer.referenceWalkFirstReturnProbability.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)

### Additional ingredients in the proof

- [Definition 1.56 · Transition probability of the reference walk](../results/DirectedPolymer.referenceWalkTransitionProbability.md) · definition · `DirectedPolymer.referenceWalkTransitionProbability` · [map](DirectedPolymer.referenceWalkTransitionProbability.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 1.51 · Second-moment criterion via exponential moments](../results/DirectedPolymer.normalizedPointToPlane_second_moment_iff_exp_mul_meeting_probability.md) · theorem · `DirectedPolymer.normalizedPointToPlane_second_moment_iff_exp_mul_meeting_probability` · [map](DirectedPolymer.normalizedPointToPlane_second_moment_iff_exp_mul_meeting_probability.md)
- [Theorem 1.50 · Second-moment criterion via the meeting probability](../results/DirectedPolymer.normalizedPointToPlane_second_moment_iff_meeting_probability.md) · theorem · `DirectedPolymer.normalizedPointToPlane_second_moment_iff_meeting_probability` · [map](DirectedPolymer.normalizedPointToPlane_second_moment_iff_meeting_probability.md)
- [Theorem 1.49 · Expected number of meetings from the probability of meeting again](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_eq_meeting_probability_div.md) · theorem · `DirectedPolymer.referenceWalkCollisionGreenFunction_eq_meeting_probability_div` · [map](DirectedPolymer.referenceWalkCollisionGreenFunction_eq_meeting_probability_div.md)
- [Theorem 1.43 · First return decomposition](../results/DirectedPolymer.referenceWalk_first_return_renewal.md) · theorem · `DirectedPolymer.referenceWalk_first_return_renewal` · [map](DirectedPolymer.referenceWalk_first_return_renewal.md)
- [Theorem 1.48 · Distribution of the total number of meetings](../results/DirectedPolymer.referenceWalk_total_collisions_geometric.md) · theorem · `DirectedPolymer.referenceWalk_total_collisions_geometric` · [map](DirectedPolymer.referenceWalk_total_collisions_geometric.md)
- [Theorem 1.47 · Limiting tail probabilities for the number of meetings](../results/DirectedPolymer.tendsto_referenceWalk_collision_probabilities.md) · theorem · `DirectedPolymer.tendsto_referenceWalk_collision_probabilities` · [map](DirectedPolymer.tendsto_referenceWalk_collision_probabilities.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
