# Theorem 4.11 · Geometric bound on exponential moments of the collision count — dependency map

[Interactive map](DirectedPolymer.referenceWalk_collision_moment_le_of_variance_mul_green_lt_one.html) · [Dependency data](DirectedPolymer.referenceWalk_collision_moment_le_of_variance_mul_green_lt_one.json) · [Theorem 4.11 · Geometric bound on exponential moments of the collision count](../results/DirectedPolymer.referenceWalk_collision_moment_le_of_variance_mul_green_lt_one.md)

## Using the theorem

```lean
import DirectedPolymer.CollisionSecondMoments
#check DirectedPolymer.referenceWalk_collision_moment_le_of_variance_mul_green_lt_one
```

One import loads the prerequisites. Use an extended nonnegative reward t satisfying tG < 1.

Use an extended nonnegative reward t satisfying tG < 1. For every n, the walk expectation of (1 + t) raised to Lₙ is at most 1/(1 − tG).

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Geometric bound for rewarded meetings” uses “Expected number of meetings at positive times”.

“Geometric bound for rewarded meetings” uses “Counting meetings after the starting point”.

“Expected number of meetings at positive times” uses “Meeting probability at a fixed time”.

“Counting meetings after the starting point” uses “Position at a specified time”.

## All indexed dependencies (7)

### Named in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 4.4 · Collision count at positive times](../results/DirectedPolymer.pathCollisionLocalTime.md) · definition · `DirectedPolymer.pathCollisionLocalTime` · [map](DirectedPolymer.pathCollisionLocalTime.md)
- [Definition 4.6 · Collision Green function](../results/DirectedPolymer.referenceWalkCollisionGreenFunction.md) · definition · `DirectedPolymer.referenceWalkCollisionGreenFunction` · [map](DirectedPolymer.referenceWalkCollisionGreenFunction.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Through terms in the type

- [Definition 4.5 · Meeting probability at a fixed time](../results/DirectedPolymer.referenceWalkCollisionProbability.md) · definition · `DirectedPolymer.referenceWalkCollisionProbability` · [map](DirectedPolymer.referenceWalkCollisionProbability.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)

## Used by (1)

### Second moments and convergence

- [Theorem 4.19 · L² convergence under the second-moment condition](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_tendsto_L2_of_variance_mul_green_lt_one.md) · theorem · `DirectedPolymer.normalizedPointToPlanePartitionFunction_tendsto_L2_of_variance_mul_green_lt_one` · [map](DirectedPolymer.normalizedPointToPlanePartitionFunction_tendsto_L2_of_variance_mul_green_lt_one.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
