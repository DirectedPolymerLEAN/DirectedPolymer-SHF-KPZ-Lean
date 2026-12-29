# Theorem 2.31 · Bound on the probability of ending in a specified cell — dependency map

[Interactive map](DirectedPolymer.referenceWalk_probability_coarseLatticeCell_le.html) · [Dependency data](DirectedPolymer.referenceWalk_probability_coarseLatticeCell_le.json) · [Theorem 2.31 · Bound on the probability of ending in a specified cell](../results/DirectedPolymer.referenceWalk_probability_coarseLatticeCell_le.md)

## Using the theorem

```lean
import DirectedPolymer.WalkBounds
#check DirectedPolymer.referenceWalk_probability_coarseLatticeCell_le
```

One import loads the prerequisites. Use i < j for displacements. A common parameter c means E[exp(tX)] ≤ exp(ct²/2) for every real t and every coordinate X. In the cell estimates the duration is at most the square of the side length.

Start at time zero anywhere in cell I_(u) of side ℓ. For 1 ≤ n ≤ ℓ² and common subgaussian parameter c > 0, the probability of ending in I_(u+y) at time n is at most 2d exp(−a²/(2c)), where a is the larger of zero and ‖y‖∞ − 1.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Bound on the probability of ending in a specified cell” uses “Half-open lattice cells”.

“Bound on the probability of ending in a specified cell” uses “Position at a specified time”.

“Bound on the probability of ending in a specified cell” shares an internal proof step with “Exponential bound for displacement between two times”. The public counterpart is outside the dependency count.

“Half-open lattice cells” uses “Sites in the integer lattice”.

“Position at a specified time” uses “A finite sequence of increments”.

## All indexed dependencies (4)

### Named in the type

- [Definition 2.21 · Half-open lattice cells](../results/DirectedPolymer.coarseLatticeCell.md) · definition · `DirectedPolymer.coarseLatticeCell` · [map](DirectedPolymer.coarseLatticeCell.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 2.32 · Uniform tail bound for powers of endpoint probabilities of distant cells](../results/DirectedPolymer.referenceWalk_coarseLatticeCell_fractional_moment_tail.md) · theorem · `DirectedPolymer.referenceWalk_coarseLatticeCell_fractional_moment_tail` · [map](DirectedPolymer.referenceWalk_coarseLatticeCell_fractional_moment_tail.md)
- [Theorem 2.28 · Exponential bound for displacement between two times](../results/DirectedPolymer.referenceWalk_displacement_le_of_subgaussian.md) · theorem · `DirectedPolymer.referenceWalk_displacement_le_of_subgaussian` · [map](DirectedPolymer.referenceWalk_displacement_le_of_subgaussian.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
