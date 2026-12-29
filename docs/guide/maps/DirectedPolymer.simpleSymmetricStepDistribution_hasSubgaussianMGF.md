# Theorem 2.29 · Subgaussian bound for a simple symmetric step — dependency map

[Interactive map](DirectedPolymer.simpleSymmetricStepDistribution_hasSubgaussianMGF.html) · [Dependency data](DirectedPolymer.simpleSymmetricStepDistribution_hasSubgaussianMGF.json) · [Theorem 2.29 · Subgaussian bound for a simple symmetric step](../results/DirectedPolymer.simpleSymmetricStepDistribution_hasSubgaussianMGF.md)

## Using the theorem

```lean
import DirectedPolymer.WalkBounds
#check DirectedPolymer.simpleSymmetricStepDistribution_hasSubgaussianMGF
```

One import loads the prerequisites. Use i < j for displacements. A common parameter c means E[exp(tX)] ≤ exp(ct²/2) for every real t and every coordinate X. In the cell estimates the duration is at most the square of the side length.

For any positive dimension and any coordinate Z_(b) of a simple symmetric step, E[exp(λZ_(b))] ≤ exp(λ²/2) for every real λ. Thus the common subgaussian parameter can be taken to be one.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Subgaussian bound for a simple symmetric step” uses “The simple symmetric step law”.

“Subgaussian bound for a simple symmetric step” shares an internal proof step with “First and second moments of a simple symmetric step”. The public counterpart is outside the dependency count.

“The simple symmetric step law” uses “Sites in the integer lattice”.

## All indexed dependencies (2)

### Named in the type

- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 1.15 · Simple symmetric increment law](../results/DirectedPolymer.simpleSymmetricStepDistribution.md) · definition · `DirectedPolymer.simpleSymmetricStepDistribution` · [map](DirectedPolymer.simpleSymmetricStepDistribution.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 2.30 · Exponential displacement bound for simple symmetric walk](../results/DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le_exp.md) · theorem · `DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le_exp` · [map](DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le_exp.md)
- [Theorem 2.25 · First and second moments of a simple symmetric step](../results/DirectedPolymer.simpleSymmetricStepDistribution_mean_and_second_moment.md) · theorem · `DirectedPolymer.simpleSymmetricStepDistribution_mean_and_second_moment` · [map](DirectedPolymer.simpleSymmetricStepDistribution_mean_and_second_moment.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
