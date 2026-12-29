# Theorem 2.28 · Exponential bound for displacement between two times — dependency map

[Interactive map](DirectedPolymer.referenceWalk_displacement_le_of_subgaussian.html) · [Dependency data](DirectedPolymer.referenceWalk_displacement_le_of_subgaussian.json) · [Theorem 2.28 · Exponential bound for displacement between two times](../results/DirectedPolymer.referenceWalk_displacement_le_of_subgaussian.md)

## Using the theorem

```lean
import DirectedPolymer.WalkBounds
#check DirectedPolymer.referenceWalk_displacement_le_of_subgaussian
```

One import loads the prerequisites. Use i < j for displacements. A common parameter c means E[exp(tX)] ≤ exp(ct²/2) for every real t and every coordinate X. In the cell estimates the duration is at most the square of the side length.

Distance between two sites means the largest absolute difference between their corresponding coordinates. Suppose each step coordinate satisfies the subgaussian bound with the same c > 0. For every r ≥ 0 the probability that the distance from Sᵢ to Sⱼ is at least r is at most 2d exp(−r²/(2c(j − i))).

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Exponential bound for displacement between two times” uses “Position at a specified time”.

“Position at a specified time” uses “A finite sequence of increments”.

## All indexed dependencies (3)

### Named in the type

- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)

## Used by (1)

### Random walks and collisions

- [Theorem 2.19 · Gaussian upper bound for transition probabilities](../results/DirectedPolymer.referenceWalkTransitionProbability_gaussian_upper.md) · theorem · `DirectedPolymer.referenceWalkTransitionProbability_gaussian_upper` · [map](DirectedPolymer.referenceWalkTransitionProbability_gaussian_upper.md)

## Common internal steps outside the counts

- [Theorem 2.30 · Exponential displacement bound for simple symmetric walk](../results/DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le_exp.md) · theorem · `DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le_exp` · [map](DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le_exp.md)
- [Theorem 2.31 · Bound on the probability of ending in a specified cell](../results/DirectedPolymer.referenceWalk_probability_coarseLatticeCell_le.md) · theorem · `DirectedPolymer.referenceWalk_probability_coarseLatticeCell_le` · [map](DirectedPolymer.referenceWalk_probability_coarseLatticeCell_le.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
