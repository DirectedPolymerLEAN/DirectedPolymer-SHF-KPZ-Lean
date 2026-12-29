# Theorem 2.19 · Gaussian upper bound for transition probabilities — dependency map

[Interactive map](DirectedPolymer.referenceWalkTransitionProbability_gaussian_upper.html) · [Dependency data](DirectedPolymer.referenceWalkTransitionProbability_gaussian_upper.json) · [Theorem 2.19 · Gaussian upper bound for transition probabilities](../results/DirectedPolymer.referenceWalkTransitionProbability_gaussian_upper.md)

## Using the theorem

```lean
import DirectedPolymer.ReferenceWalkExtensions
#check DirectedPolymer.referenceWalkTransitionProbability_gaussian_upper
```

One import loads the prerequisites. For the two-sided meeting estimate use finite coordinate second moments. For the exponential estimates require E[exp(tX)] ≤ exp(ct²/2) for each step coordinate X and all real t, with c > 0. Use i < j for a time interval.

Fix the step law. One constant C > 0 works for every admissible subgaussian parameter c > 0, every duration t = n − m > 0 and all sites x,y. The probability of going from x to y in t steps is at most C t^(−d′/2) exp(−‖y − x‖∞²/(4ct)), where d′ is the affine dimension of the step support.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Gaussian upper bound for transition probabilities” uses “Transition bound in the affine dimension”.

“Gaussian upper bound for transition probabilities” uses “Exponential bound for displacement between two times”.

“Transition bound in the affine dimension” uses “Affine dimension of the step support”.

“Exponential bound for displacement between two times” uses “Position at a specified time”.

## All indexed dependencies (8)

### Named in the type

- [Definition 2.1 · Affine dimension of the step support](../results/DirectedPolymer.stepDistributionSupportAffineDimension.md) · definition · `DirectedPolymer.stepDistributionSupportAffineDimension` · [map](DirectedPolymer.stepDistributionSupportAffineDimension.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 1.56 · Transition probability of the reference walk](../results/DirectedPolymer.referenceWalkTransitionProbability.md) · definition · `DirectedPolymer.referenceWalkTransitionProbability` · [map](DirectedPolymer.referenceWalkTransitionProbability.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)

### Additional ingredients in the proof

- [Theorem 2.28 · Exponential bound for displacement between two times](../results/DirectedPolymer.referenceWalk_displacement_le_of_subgaussian.md) · theorem · `DirectedPolymer.referenceWalk_displacement_le_of_subgaussian` · [map](DirectedPolymer.referenceWalk_displacement_le_of_subgaussian.md)
- [Theorem 2.8 · Transition bound in terms of affine dimension](../results/DirectedPolymer.referenceWalkTransitionProbability_upper.md) · theorem · `DirectedPolymer.referenceWalkTransitionProbability_upper` · [map](DirectedPolymer.referenceWalkTransitionProbability_upper.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
