# Theorem 2.30 · Exponential displacement bound for simple symmetric walk — dependency map

[Interactive map](DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le_exp.html) · [Dependency data](DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le_exp.json) · [Theorem 2.30 · Exponential displacement bound for simple symmetric walk](../results/DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le_exp.md)

## Using the theorem

```lean
import DirectedPolymer.WalkBounds
#check DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le_exp
```

One import loads the prerequisites. Use i < j for displacements. A common parameter c means E[exp(tX)] ≤ exp(ct²/2) for every real t and every coordinate X. In the cell estimates the duration is at most the square of the side length.

Distance between two sites means the largest absolute difference between their corresponding coordinates. For simple symmetric walk the probability that the distance between Sᵢ and Sⱼ is at least r ≥ 0 is at most 2d exp(−r²/(2(j − i))).

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Exponential displacement bound for simple symmetric walk” shares an internal proof step with “Exponential bound for displacement between two times”. The public counterpart is outside the dependency count.

“Exponential displacement bound for simple symmetric walk” shares an internal proof step with “Subgaussian bound for a simple symmetric step”. The public counterpart is outside the dependency count.

“Exponential displacement bound for simple symmetric walk” uses “The simple symmetric step law”.

## All indexed dependencies (4)

### Named in the type

- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 1.15 · Simple symmetric increment law](../results/DirectedPolymer.simpleSymmetricStepDistribution.md) · definition · `DirectedPolymer.simpleSymmetricStepDistribution` · [map](DirectedPolymer.simpleSymmetricStepDistribution.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 2.28 · Exponential bound for displacement between two times](../results/DirectedPolymer.referenceWalk_displacement_le_of_subgaussian.md) · theorem · `DirectedPolymer.referenceWalk_displacement_le_of_subgaussian` · [map](DirectedPolymer.referenceWalk_displacement_le_of_subgaussian.md)
- [Theorem 2.29 · Subgaussian bound for a simple symmetric step](../results/DirectedPolymer.simpleSymmetricStepDistribution_hasSubgaussianMGF.md) · theorem · `DirectedPolymer.simpleSymmetricStepDistribution_hasSubgaussianMGF` · [map](DirectedPolymer.simpleSymmetricStepDistribution_hasSubgaussianMGF.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
