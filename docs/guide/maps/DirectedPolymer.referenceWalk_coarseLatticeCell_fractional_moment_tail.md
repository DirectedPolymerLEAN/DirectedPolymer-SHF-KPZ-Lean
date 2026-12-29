# Theorem 2.32 · Uniform tail bound for powers of endpoint probabilities of distant cells — dependency map

[Interactive map](DirectedPolymer.referenceWalk_coarseLatticeCell_fractional_moment_tail.html) · [Dependency data](DirectedPolymer.referenceWalk_coarseLatticeCell_fractional_moment_tail.json) · [Theorem 2.32 · Uniform tail bound for powers of endpoint probabilities of distant cells](../results/DirectedPolymer.referenceWalk_coarseLatticeCell_fractional_moment_tail.md)

## Using the theorem

```lean
import DirectedPolymer.WalkBounds
#check DirectedPolymer.referenceWalk_coarseLatticeCell_fractional_moment_tail
```

One import loads the prerequisites. Use i < j for displacements. A common parameter c means E[exp(tX)] ≤ exp(ct²/2) for every real t and every coordinate X. In the cell estimates the duration is at most the square of the side length.

Fix d, a common subgaussian parameter c > 0, θ > 0 and ε > 0. For each destination cell I_(u+y), take the supremum over starts in I_(u) of the probability of ending there at time n. Raise each supremum to the power θ. The sum over ‖y‖∞ ≥ R is at most ε for one positive integer R that works for every such step law, starting cell, side length ℓ and time 1 ≤ n ≤ ℓ².

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Uniform tail bound for powers of endpoint probabilities of distant cells” uses “Half-open lattice cells”.

“Uniform tail bound for powers of endpoint probabilities of distant cells” uses “Position at a specified time”.

“Uniform tail bound for powers of endpoint probabilities of distant cells” shares an internal proof step with “Bound on the probability of ending in a specified cell”. The public counterpart is outside the dependency count.

“Half-open lattice cells” uses “Sites in the integer lattice”.

“Position at a specified time” uses “A finite sequence of increments”.

## All indexed dependencies (4)

### Named in the type

- [Definition 2.21 · Half-open lattice cells](../results/DirectedPolymer.coarseLatticeCell.md) · definition · `DirectedPolymer.coarseLatticeCell` · [map](DirectedPolymer.coarseLatticeCell.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)

## Used by (4)

### Changes of measure and coarse graining

- [Theorem 7.6 · Weighted block criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction` · [map](DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction.md)

### Changes of measure and negative free energy

- [Theorem 19.1 · Single-event criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell` · [map](DirectedPolymer.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell.md)
- [Theorem 19.7 · Weighted criterion for negative free energy on one starting cell](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction_one_cell.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction_one_cell` · [map](DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction_one_cell.md)
- [Theorem 19.8 · Single-event criterion at exponent one half for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_le_neg_two_mul_log_two_div_of_sizeBiasedDisorderMeasure_event.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_le_neg_two_mul_log_two_div_of_sizeBiasedDisorderMeasure_event` · [map](DirectedPolymer.normalizedFreeEnergy_le_neg_two_mul_log_two_div_of_sizeBiasedDisorderMeasure_event.md)

## Common internal steps outside the counts

- [Theorem 2.31 · Bound on the probability of ending in a specified cell](../results/DirectedPolymer.referenceWalk_probability_coarseLatticeCell_le.md) · theorem · `DirectedPolymer.referenceWalk_probability_coarseLatticeCell_le` · [map](DirectedPolymer.referenceWalk_probability_coarseLatticeCell_le.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
