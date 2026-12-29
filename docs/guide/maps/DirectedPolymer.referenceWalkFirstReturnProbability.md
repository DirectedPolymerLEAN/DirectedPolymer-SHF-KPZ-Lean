# Definition 1.40 · First return probability at a fixed time — dependency map

[Interactive map](DirectedPolymer.referenceWalkFirstReturnProbability.html) · [Dependency data](DirectedPolymer.referenceWalkFirstReturnProbability.json) · [Definition 1.40 · First return probability at a fixed time](../results/DirectedPolymer.referenceWalkFirstReturnProbability.md)

## Using the definition

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.referenceWalkFirstReturnProbability
```

One import loads the prerequisites. Take independent walks with the same step law. A first return or further meeting is always at a strictly positive time.

At time n > 0 take the probability that the walk is at the origin and avoided the origin at every strictly intermediate time. Set the first return probability at time zero to zero.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“First return at a given time” uses “Position at a specified time”.

“First return at a given time” uses “Probability of an increment sequence”.

“Position at a specified time” uses “A finite sequence of increments”.

“Probability of an increment sequence” uses “A finite sequence of increments”.

## All indexed dependencies (4)

### Named in the type

- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Additional ingredients in the construction

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)

## Used by (10)

### Paths and partition functions

- [Theorem 1.45 · Meeting probability via the difference walk](../results/DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability.md) · theorem · `DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability` · [map](DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability.md)
- [Theorem 1.46 · Meeting probability for simple symmetric walks](../results/DirectedPolymer.referenceWalkMeetingProbability_simpleSymmetric_eq_return_probability.md) · theorem · `DirectedPolymer.referenceWalkMeetingProbability_simpleSymmetric_eq_return_probability` · [map](DirectedPolymer.referenceWalkMeetingProbability_simpleSymmetric_eq_return_probability.md)
- [Theorem 1.49 · Expected number of meetings from the probability of meeting again](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_eq_meeting_probability_div.md) · theorem · `DirectedPolymer.referenceWalkCollisionGreenFunction_eq_meeting_probability_div` · [map](DirectedPolymer.referenceWalkCollisionGreenFunction_eq_meeting_probability_div.md)
- [Theorem 1.44 · First meeting and first return of the difference walk](../results/DirectedPolymer.referenceWalkFirstReturnProbability_differenceStepDistribution.md) · theorem · `DirectedPolymer.referenceWalkFirstReturnProbability_differenceStepDistribution` · [map](DirectedPolymer.referenceWalkFirstReturnProbability_differenceStepDistribution.md)
- [Theorem 1.47 · Limiting tail probabilities for the number of meetings](../results/DirectedPolymer.tendsto_referenceWalk_collision_probabilities.md) · theorem · `DirectedPolymer.tendsto_referenceWalk_collision_probabilities` · [map](DirectedPolymer.tendsto_referenceWalk_collision_probabilities.md)
- [Definition 1.41 · Probability of return to the origin](../results/DirectedPolymer.referenceWalkReturnProbability.md) · definition · `DirectedPolymer.referenceWalkReturnProbability` · [map](DirectedPolymer.referenceWalkReturnProbability.md)
- [Theorem 1.48 · Distribution of the total number of meetings](../results/DirectedPolymer.referenceWalk_total_collisions_geometric.md) · theorem · `DirectedPolymer.referenceWalk_total_collisions_geometric` · [map](DirectedPolymer.referenceWalk_total_collisions_geometric.md)
- [Theorem 1.51 · Second-moment criterion via exponential moments](../results/DirectedPolymer.normalizedPointToPlane_second_moment_iff_exp_mul_meeting_probability.md) · theorem · `DirectedPolymer.normalizedPointToPlane_second_moment_iff_exp_mul_meeting_probability` · [map](DirectedPolymer.normalizedPointToPlane_second_moment_iff_exp_mul_meeting_probability.md)
- [Theorem 1.43 · First return decomposition](../results/DirectedPolymer.referenceWalk_first_return_renewal.md) · theorem · `DirectedPolymer.referenceWalk_first_return_renewal` · [map](DirectedPolymer.referenceWalk_first_return_renewal.md)
- [Theorem 1.50 · Second-moment criterion via the meeting probability](../results/DirectedPolymer.normalizedPointToPlane_second_moment_iff_meeting_probability.md) · theorem · `DirectedPolymer.normalizedPointToPlane_second_moment_iff_meeting_probability` · [map](DirectedPolymer.normalizedPointToPlane_second_moment_iff_meeting_probability.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
