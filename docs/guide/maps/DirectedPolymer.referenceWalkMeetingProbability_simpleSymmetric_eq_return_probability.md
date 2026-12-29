# Theorem 1.46 · Meeting probability for simple symmetric walks — dependency map

[Interactive map](DirectedPolymer.referenceWalkMeetingProbability_simpleSymmetric_eq_return_probability.html) · [Dependency data](DirectedPolymer.referenceWalkMeetingProbability_simpleSymmetric_eq_return_probability.json) · [Theorem 1.46 · Meeting probability for simple symmetric walks](../results/DirectedPolymer.referenceWalkMeetingProbability_simpleSymmetric_eq_return_probability.md)

## Using the theorem

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.referenceWalkMeetingProbability_simpleSymmetric_eq_return_probability
```

One import loads the prerequisites. Take independent walks with the same step law. A first return or further meeting is always at a strictly positive time.

In any positive dimension, the probability of a further meeting equals the probability that one simple symmetric walk ever returns. The difference walk has the law of the original walk observed at even times, and all returns have even times. For a deterministic nonzero step two walks always meet but a single walk never returns.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Ever meeting for simple symmetric walk” uses “Meeting and even-time return for simple symmetric walk”.

“Ever meeting for simple symmetric walk” uses “Meeting at a given time and return of the difference walk”.

“Ever meeting for simple symmetric walk” uses “Probability of a further meeting”.

“Meeting and even-time return for simple symmetric walk” uses “Meeting probability from transition probabilities”.

“Meeting at a given time and return of the difference walk” uses “Meeting probability from transition probabilities”.

## All indexed dependencies (15)

### Named in the type

- [Definition 1.42 · Probability that two walks meet again](../results/DirectedPolymer.referenceWalkMeetingProbability.md) · definition · `DirectedPolymer.referenceWalkMeetingProbability` · [map](DirectedPolymer.referenceWalkMeetingProbability.md)
- [Definition 1.41 · Probability of return to the origin](../results/DirectedPolymer.referenceWalkReturnProbability.md) · definition · `DirectedPolymer.referenceWalkReturnProbability` · [map](DirectedPolymer.referenceWalkReturnProbability.md)
- [Definition 1.15 · Simple symmetric increment law](../results/DirectedPolymer.simpleSymmetricStepDistribution.md) · definition · `DirectedPolymer.simpleSymmetricStepDistribution` · [map](DirectedPolymer.simpleSymmetricStepDistribution.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 4.4 · Collision count at positive times](../results/DirectedPolymer.pathCollisionLocalTime.md) · definition · `DirectedPolymer.pathCollisionLocalTime` · [map](DirectedPolymer.pathCollisionLocalTime.md)
- [Definition 1.40 · First return probability at a fixed time](../results/DirectedPolymer.referenceWalkFirstReturnProbability.md) · definition · `DirectedPolymer.referenceWalkFirstReturnProbability` · [map](DirectedPolymer.referenceWalkFirstReturnProbability.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Additional ingredients in the proof

- [Definition 2.4 · Increment law of the difference walk](../results/DirectedPolymer.differenceStepDistribution.md) · definition · `DirectedPolymer.differenceStepDistribution` · [map](DirectedPolymer.differenceStepDistribution.md)
- [Theorem 2.14 · Meeting and even-time return for simple symmetric walk](../results/DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_eq_return_probability.md) · theorem · `DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_eq_return_probability` · [map](DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_eq_return_probability.md)
- [Theorem 2.6 · Meeting probability via return at a fixed time](../results/DirectedPolymer.referenceWalkCollisionProbability_eq_difference_return_probability.md) · theorem · `DirectedPolymer.referenceWalkCollisionProbability_eq_difference_return_probability` · [map](DirectedPolymer.referenceWalkCollisionProbability_eq_difference_return_probability.md)
- [Definition 4.5 · Meeting probability at a fixed time](../results/DirectedPolymer.referenceWalkCollisionProbability.md) · definition · `DirectedPolymer.referenceWalkCollisionProbability` · [map](DirectedPolymer.referenceWalkCollisionProbability.md)
- [Theorem 4.8 · Meeting probability from transition probabilities](../results/DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq.md) · theorem · `DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq` · [map](DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq.md)
- [Definition 1.56 · Transition probability of the reference walk](../results/DirectedPolymer.referenceWalkTransitionProbability.md) · definition · `DirectedPolymer.referenceWalkTransitionProbability` · [map](DirectedPolymer.referenceWalkTransitionProbability.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 1.43 · First return decomposition](../results/DirectedPolymer.referenceWalk_first_return_renewal.md) · theorem · `DirectedPolymer.referenceWalk_first_return_renewal` · [map](DirectedPolymer.referenceWalk_first_return_renewal.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
