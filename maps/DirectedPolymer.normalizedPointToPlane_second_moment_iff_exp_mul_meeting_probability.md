# Theorem 1.51 · Second-moment criterion via exponential moments — dependency map

[Interactive map](DirectedPolymer.normalizedPointToPlane_second_moment_iff_exp_mul_meeting_probability.html) · [Dependency data](DirectedPolymer.normalizedPointToPlane_second_moment_iff_exp_mul_meeting_probability.json) · [Theorem 1.51 · Second-moment criterion via exponential moments](../results/DirectedPolymer.normalizedPointToPlane_second_moment_iff_exp_mul_meeting_probability.md)

## Using the theorem

```lean
import DirectedPolymer.PolymerAndWalkIdentities
#check DirectedPolymer.normalizedPointToPlane_second_moment_iff_exp_mul_meeting_probability
```

One import loads the prerequisites. Take the independent field with common law ν and a finite exponential moment at β. Use the same starting time and site for all durations. Write π(p) for the probability that two independent walks with step law p, both starting at the origin, meet again at a strictly positive time.

Suppose also that the exponential moment at 2β is finite and π(p) < 1. Write λ for the log moment generating function of one disorder variable and G for the expected number of positive-time meetings. For this fixed starting time and site, the uniform second moment bound sup_{n≥0} E[Wₙ²] < ∞ is equivalent both to σ(β)² G < 1 and to exp(λ(2β) − 2λ(β))π(p) < 1. Equality in the last inequality rules out the bound. It does not settle the disorder phase.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“The exponential-moment form of the criterion” uses “The sharp second-moment criterion”.

“The exponential-moment form of the criterion” shares an internal proof step with “Expected count from the probability of a further meeting”. The public counterpart is outside the dependency count.

“The exponential-moment form of the criterion” uses “When is the variance finite?”.

“The sharp second-moment criterion” uses “Two paths in the same environment”.

The internal step shared with “Expected count from the probability of a further meeting” uses “Expected number of meetings at positive times”.

“When is the variance finite?” uses “Variance of a normalized weight”.

## All indexed dependencies (29)

### Named in the type

- [Definition 4.6 · Collision Green function](../results/DirectedPolymer.referenceWalkCollisionGreenFunction.md) · definition · `DirectedPolymer.referenceWalkCollisionGreenFunction` · [map](DirectedPolymer.referenceWalkCollisionGreenFunction.md)
- [Definition 1.3 · Normalized partition function with a free endpoint](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPlanePartitionFunction` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction.md)
- [Definition 1.42 · Probability that two walks meet again](../results/DirectedPolymer.referenceWalkMeetingProbability.md) · definition · `DirectedPolymer.referenceWalkMeetingProbability` · [map](DirectedPolymer.referenceWalkMeetingProbability.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 4.7 · Variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeightVariance.md) · definition · `DirectedPolymer.normalizedDisorderWeightVariance` · [map](DirectedPolymer.normalizedDisorderWeightVariance.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)
- [Definition 4.4 · Collision count at positive times](../results/DirectedPolymer.pathCollisionLocalTime.md) · definition · `DirectedPolymer.pathCollisionLocalTime` · [map](DirectedPolymer.pathCollisionLocalTime.md)
- [Definition 1.14 · Gibbs weight at a single site](../results/DirectedPolymer.gibbsFactor.md) · definition · `DirectedPolymer.gibbsFactor` · [map](DirectedPolymer.gibbsFactor.md)
- [Definition 4.5 · Meeting probability at a fixed time](../results/DirectedPolymer.referenceWalkCollisionProbability.md) · definition · `DirectedPolymer.referenceWalkCollisionProbability` · [map](DirectedPolymer.referenceWalkCollisionProbability.md)
- [Definition 1.55 · Normalized partition function with a fixed endpoint](../results/DirectedPolymer.normalizedPointToPointPartitionFunction.md) · definition · `DirectedPolymer.normalizedPointToPointPartitionFunction` · [map](DirectedPolymer.normalizedPointToPointPartitionFunction.md)
- [Definition 1.10 · Partition function with a fixed endpoint](../results/DirectedPolymer.pointToPointPartitionFunction.md) · definition · `DirectedPolymer.pointToPointPartitionFunction` · [map](DirectedPolymer.pointToPointPartitionFunction.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Definition 1.8 · Product of site weights along a path](../results/DirectedPolymer.pathWeight.md) · definition · `DirectedPolymer.pathWeight` · [map](DirectedPolymer.pathWeight.md)
- [Definition 1.9 · Unnormalized mass of a path](../results/DirectedPolymer.unnormalizedPolymerWeight.md) · definition · `DirectedPolymer.unnormalizedPolymerWeight` · [map](DirectedPolymer.unnormalizedPolymerWeight.md)

### Additional ingredients in the proof

- [Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · definition · `DirectedPolymer.annealedFreeEnergy` · [map](DirectedPolymer.annealedFreeEnergy.md)
- [Definition 2.4 · Increment law of the difference walk](../results/DirectedPolymer.differenceStepDistribution.md) · definition · `DirectedPolymer.differenceStepDistribution` · [map](DirectedPolymer.differenceStepDistribution.md)
- [Definition 1.40 · First return probability at a fixed time](../results/DirectedPolymer.referenceWalkFirstReturnProbability.md) · definition · `DirectedPolymer.referenceWalkFirstReturnProbability` · [map](DirectedPolymer.referenceWalkFirstReturnProbability.md)
- [Theorem 2.6 · Meeting probability via return at a fixed time](../results/DirectedPolymer.referenceWalkCollisionProbability_eq_difference_return_probability.md) · theorem · `DirectedPolymer.referenceWalkCollisionProbability_eq_difference_return_probability` · [map](DirectedPolymer.referenceWalkCollisionProbability_eq_difference_return_probability.md)
- [Theorem 4.8 · Meeting probability from transition probabilities](../results/DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq.md) · theorem · `DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq` · [map](DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq.md)
- [Definition 1.54 · Field of normalized site weights](../results/DirectedPolymer.normalizedGibbsFactor.md) · definition · `DirectedPolymer.normalizedGibbsFactor` · [map](DirectedPolymer.normalizedGibbsFactor.md)
- [Definition 1.1 · Partition function with a free endpoint](../results/DirectedPolymer.pointToPlanePartitionFunction.md) · definition · `DirectedPolymer.pointToPlanePartitionFunction` · [map](DirectedPolymer.pointToPlanePartitionFunction.md)
- [Definition 1.41 · Probability of return to the origin](../results/DirectedPolymer.referenceWalkReturnProbability.md) · definition · `DirectedPolymer.referenceWalkReturnProbability` · [map](DirectedPolymer.referenceWalkReturnProbability.md)
- [Theorem 1.11 · Point-to-plane partition function as a sum over paths](../results/DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md) · theorem · `DirectedPolymer.pointToPlanePartitionFunction_eq_tsum` · [map](DirectedPolymer.pointToPlanePartitionFunction_eq_tsum.md)
- [Theorem 4.1 · Sharp second-moment criterion](../results/DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion.md) · theorem · `DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion` · [map](DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion.md)
- [Definition 1.56 · Transition probability of the reference walk](../results/DirectedPolymer.referenceWalkTransitionProbability.md) · definition · `DirectedPolymer.referenceWalkTransitionProbability` · [map](DirectedPolymer.referenceWalkTransitionProbability.md)
- [Theorem 4.10 · Second moment from the collision count](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_second_moment_eq_collision_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_second_moment_eq_collision_moment` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_second_moment_eq_collision_moment.md)
- [Theorem 4.9 · Finiteness of the variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance.md) · theorem · `DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance` · [map](DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 1.49 · Expected number of meetings from the probability of meeting again](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_eq_meeting_probability_div.md) · theorem · `DirectedPolymer.referenceWalkCollisionGreenFunction_eq_meeting_probability_div` · [map](DirectedPolymer.referenceWalkCollisionGreenFunction_eq_meeting_probability_div.md)
- [Theorem 1.45 · Meeting probability via the difference walk](../results/DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability.md) · theorem · `DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability` · [map](DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
