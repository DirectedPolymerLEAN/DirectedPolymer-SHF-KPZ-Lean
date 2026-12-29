# Definition 1.42 · Probability that two walks meet again — dependency map

[Interactive map](DirectedPolymer.referenceWalkMeetingProbability.html) · [Dependency data](DirectedPolymer.referenceWalkMeetingProbability.json) · [Definition 1.42 · Probability that two walks meet again](../results/DirectedPolymer.referenceWalkMeetingProbability.md)

## Using the definition

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.referenceWalkMeetingProbability
```

One import loads the prerequisites. Take independent walks with the same step law. A first return or further meeting is always at a strictly positive time.

Start the two independent walks at the origin with common step law p. Take the supremum over finite durations of the probability that they meet at least once after time zero. Denote this probability by π(p).

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Probability of a further meeting” uses “Probability of an increment sequence”.

“Probability of a further meeting” uses “Counting meetings after the starting point”.

“Probability of an increment sequence” uses “A finite sequence of increments”.

“Counting meetings after the starting point” uses “Position at a specified time”.

## All indexed dependencies (5)

### Named in the type

- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Additional ingredients in the construction

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 4.4 · Collision count at positive times](../results/DirectedPolymer.pathCollisionLocalTime.md) · definition · `DirectedPolymer.pathCollisionLocalTime` · [map](DirectedPolymer.pathCollisionLocalTime.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)

## Used by (7)

### Paths and partition functions

- [Theorem 1.45 · Meeting probability via the difference walk](../results/DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability.md) · theorem · `DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability` · [map](DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability.md)
- [Theorem 1.46 · Meeting probability for simple symmetric walks](../results/DirectedPolymer.referenceWalkMeetingProbability_simpleSymmetric_eq_return_probability.md) · theorem · `DirectedPolymer.referenceWalkMeetingProbability_simpleSymmetric_eq_return_probability` · [map](DirectedPolymer.referenceWalkMeetingProbability_simpleSymmetric_eq_return_probability.md)
- [Theorem 1.49 · Expected number of meetings from the probability of meeting again](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_eq_meeting_probability_div.md) · theorem · `DirectedPolymer.referenceWalkCollisionGreenFunction_eq_meeting_probability_div` · [map](DirectedPolymer.referenceWalkCollisionGreenFunction_eq_meeting_probability_div.md)
- [Theorem 1.47 · Limiting tail probabilities for the number of meetings](../results/DirectedPolymer.tendsto_referenceWalk_collision_probabilities.md) · theorem · `DirectedPolymer.tendsto_referenceWalk_collision_probabilities` · [map](DirectedPolymer.tendsto_referenceWalk_collision_probabilities.md)
- [Theorem 1.48 · Distribution of the total number of meetings](../results/DirectedPolymer.referenceWalk_total_collisions_geometric.md) · theorem · `DirectedPolymer.referenceWalk_total_collisions_geometric` · [map](DirectedPolymer.referenceWalk_total_collisions_geometric.md)
- [Theorem 1.51 · Second-moment criterion via exponential moments](../results/DirectedPolymer.normalizedPointToPlane_second_moment_iff_exp_mul_meeting_probability.md) · theorem · `DirectedPolymer.normalizedPointToPlane_second_moment_iff_exp_mul_meeting_probability` · [map](DirectedPolymer.normalizedPointToPlane_second_moment_iff_exp_mul_meeting_probability.md)
- [Theorem 1.50 · Second-moment criterion via the meeting probability](../results/DirectedPolymer.normalizedPointToPlane_second_moment_iff_meeting_probability.md) · theorem · `DirectedPolymer.normalizedPointToPlane_second_moment_iff_meeting_probability` · [map](DirectedPolymer.normalizedPointToPlane_second_moment_iff_meeting_probability.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
