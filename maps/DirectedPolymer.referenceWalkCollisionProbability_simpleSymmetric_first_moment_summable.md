# Theorem 2.17 · Finite time-weighted collision sum for simple symmetric walks in d ≥ 5 — dependency map

[Interactive map](DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_first_moment_summable.html) · [Dependency data](DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_first_moment_summable.json) · [Theorem 2.17 · Finite time-weighted collision sum for simple symmetric walks in d ≥ 5](../results/DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_first_moment_summable.md)

## Using the theorem

```lean
import DirectedPolymer.ReferenceWalk.Estimates
#check DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_first_moment_summable
```

One import loads the prerequisites. Use the nearest-neighbor walk, with probability 1/(2d) in each signed coordinate direction.

For simple symmetric walk in d ≥ 5 the time-weighted collision sum is finite.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Finite time-weighted collision sum for simple symmetric walks in d ≥ 5” uses “Meeting probability from transition probabilities”.

“Finite time-weighted collision sum for simple symmetric walks in d ≥ 5” uses “Affine dimension of the step support”.

“Finite time-weighted collision sum for simple symmetric walks in d ≥ 5” uses “The simple symmetric step law”.

“Meeting probability from transition probabilities” uses “Meeting probability at a fixed time”.

“Affine dimension of the step support” uses “Sites in the integer lattice”.

“The simple symmetric step law” uses “Sites in the integer lattice”.

## All indexed dependencies (9)

### Named in the type

- [Definition 4.5 · Meeting probability at a fixed time](../results/DirectedPolymer.referenceWalkCollisionProbability.md) · definition · `DirectedPolymer.referenceWalkCollisionProbability` · [map](DirectedPolymer.referenceWalkCollisionProbability.md)
- [Definition 1.15 · Simple symmetric increment law](../results/DirectedPolymer.simpleSymmetricStepDistribution.md) · definition · `DirectedPolymer.simpleSymmetricStepDistribution` · [map](DirectedPolymer.simpleSymmetricStepDistribution.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Additional ingredients in the proof

- [Definition 2.1 · Affine dimension of the step support](../results/DirectedPolymer.stepDistributionSupportAffineDimension.md) · definition · `DirectedPolymer.stepDistributionSupportAffineDimension` · [map](DirectedPolymer.stepDistributionSupportAffineDimension.md)
- [Theorem 4.8 · Meeting probability from transition probabilities](../results/DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq.md) · theorem · `DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq` · [map](DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq.md)
- [Definition 1.56 · Transition probability of the reference walk](../results/DirectedPolymer.referenceWalkTransitionProbability.md) · definition · `DirectedPolymer.referenceWalkTransitionProbability` · [map](DirectedPolymer.referenceWalkTransitionProbability.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
