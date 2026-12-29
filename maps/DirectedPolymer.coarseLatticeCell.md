# Definition 2.21 · Half-open lattice cells — dependency map

[Interactive map](DirectedPolymer.coarseLatticeCell.html) · [Dependency data](DirectedPolymer.coarseLatticeCell.json) · [Definition 2.21 · Half-open lattice cells](../results/DirectedPolymer.coarseLatticeCell.md)

## Using the definition

```lean
import DirectedPolymer.WalkBounds
#check DirectedPolymer.coarseLatticeCell
```

One import loads the prerequisites. For the displacement bounds take i < j. The walk distance is the largest absolute coordinate difference. The second moment controlling it uses the Euclidean norm.

For an integer side length ℓ ≥ 1 and lattice label y, the cell I_(y) consists of the sites x satisfying ℓy_(b) ≤ x_(b) < ℓ(y_(b) + 1) in every coordinate b. The lower face is included and the upper face is excluded.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Half-open lattice cells” uses “Sites in the integer lattice”.

## All indexed dependencies (1)

### Named in the type

- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

## Used by (6)

### Random walks and collisions

- [Theorem 2.31 · Bound on the probability of ending in a specified cell](../results/DirectedPolymer.referenceWalk_probability_coarseLatticeCell_le.md) · theorem · `DirectedPolymer.referenceWalk_probability_coarseLatticeCell_le` · [map](DirectedPolymer.referenceWalk_probability_coarseLatticeCell_le.md)
- [Theorem 2.32 · Uniform tail bound for powers of endpoint probabilities of distant cells](../results/DirectedPolymer.referenceWalk_coarseLatticeCell_fractional_moment_tail.md) · theorem · `DirectedPolymer.referenceWalk_coarseLatticeCell_fractional_moment_tail` · [map](DirectedPolymer.referenceWalk_coarseLatticeCell_fractional_moment_tail.md)

### Changes of measure and coarse graining

- [Theorem 7.6 · Weighted block criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction` · [map](DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction.md)

### Changes of measure and negative free energy

- [Theorem 19.1 · Single-event criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell` · [map](DirectedPolymer.normalizedFreeEnergy_neg_of_sizeBiasedDisorderMeasure_event_one_cell.md)
- [Theorem 19.7 · Weighted criterion for negative free energy on one starting cell](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction_one_cell.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction_one_cell` · [map](DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction_one_cell.md)
- [Theorem 19.8 · Single-event criterion at exponent one half for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_le_neg_two_mul_log_two_div_of_sizeBiasedDisorderMeasure_event.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_le_neg_two_mul_log_two_div_of_sizeBiasedDisorderMeasure_event` · [map](DirectedPolymer.normalizedFreeEnergy_le_neg_two_mul_log_two_div_of_sizeBiasedDisorderMeasure_event.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
