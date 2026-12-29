# Theorem 2.15 · Transition bound for simple symmetric walk — dependency map

[Interactive map](DirectedPolymer.referenceWalkTransitionProbability_simpleSymmetric_upper.html) · [Dependency data](DirectedPolymer.referenceWalkTransitionProbability_simpleSymmetric_upper.json) · [Theorem 2.15 · Transition bound for simple symmetric walk](../results/DirectedPolymer.referenceWalkTransitionProbability_simpleSymmetric_upper.md)

## Using the theorem

```lean
import DirectedPolymer.ReferenceWalk.Estimates
#check DirectedPolymer.referenceWalkTransitionProbability_simpleSymmetric_upper
```

One import loads the prerequisites. Use the nearest-neighbor walk, with probability 1/(2d) in each signed coordinate direction.

For every d ≥ 1 there is C > 0 depending only on d such that for duration t ≥ 1 every transition probability of simple symmetric walk is at most C t^(−d/2).

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Transition bound for simple symmetric walk” uses “Affine dimension of the step support”.

“Transition bound for simple symmetric walk” uses “Transition probability of the reference walk”.

“Transition bound for simple symmetric walk” uses “The simple symmetric step law”.

“Transition probability of the reference walk” uses “Position at a specified time”.

## All indexed dependencies (7)

### Named in the type

- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 1.15 · Simple symmetric increment law](../results/DirectedPolymer.simpleSymmetricStepDistribution.md) · definition · `DirectedPolymer.simpleSymmetricStepDistribution` · [map](DirectedPolymer.simpleSymmetricStepDistribution.md)
- [Definition 1.56 · Transition probability of the reference walk](../results/DirectedPolymer.referenceWalkTransitionProbability.md) · definition · `DirectedPolymer.referenceWalkTransitionProbability` · [map](DirectedPolymer.referenceWalkTransitionProbability.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)

### Additional ingredients in the proof

- [Definition 2.1 · Affine dimension of the step support](../results/DirectedPolymer.stepDistributionSupportAffineDimension.md) · definition · `DirectedPolymer.stepDistributionSupportAffineDimension` · [map](DirectedPolymer.stepDistributionSupportAffineDimension.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
