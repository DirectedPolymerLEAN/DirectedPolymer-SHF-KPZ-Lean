# Theorem 2.20 · Exponential bound for the maximum displacement — dependency map

[Interactive map](DirectedPolymer.referenceWalk_maximal_displacement_le_of_subgaussian.html) · [Dependency data](DirectedPolymer.referenceWalk_maximal_displacement_le_of_subgaussian.json) · [Theorem 2.20 · Exponential bound for the maximum displacement](../results/DirectedPolymer.referenceWalk_maximal_displacement_le_of_subgaussian.md)

## Using the theorem

```lean
import DirectedPolymer.ReferenceWalkExtensions
#check DirectedPolymer.referenceWalk_maximal_displacement_le_of_subgaussian
```

One import loads the prerequisites. For the two-sided meeting estimate use finite coordinate second moments. For the exponential estimates require E[exp(tX)] ≤ exp(ct²/2) for each step coordinate X and all real t, with c > 0. Use i < j for a time interval.

Distance between two sites means the largest absolute difference between their corresponding coordinates. Suppose every step coordinate satisfies the same subgaussian bound with c > 0. For any r ≥ 0 the probability that the distance from Sᵢ reaches or exceeds r at any time from i through j is at most 2d exp(−r²/(2c(j − i))). The prefactor is independent of the interval length.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Exponential bound for the maximum displacement” uses “Position at a specified time”.

“Position at a specified time” uses “A finite sequence of increments”.

## All indexed dependencies (3)

### Named in the type

- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
