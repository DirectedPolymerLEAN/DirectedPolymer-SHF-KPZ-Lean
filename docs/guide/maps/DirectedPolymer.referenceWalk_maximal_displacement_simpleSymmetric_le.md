# Theorem 2.26 · Tail bound for the maximum displacement of a simple symmetric walk — dependency map

[Interactive map](DirectedPolymer.referenceWalk_maximal_displacement_simpleSymmetric_le.html) · [Dependency data](DirectedPolymer.referenceWalk_maximal_displacement_simpleSymmetric_le.json) · [Theorem 2.26 · Tail bound for the maximum displacement of a simple symmetric walk](../results/DirectedPolymer.referenceWalk_maximal_displacement_simpleSymmetric_le.md)

## Using the theorem

```lean
import DirectedPolymer.WalkBounds
#check DirectedPolymer.referenceWalk_maximal_displacement_simpleSymmetric_le
```

One import loads the prerequisites. For the displacement bounds take i < j. The walk distance is the largest absolute coordinate difference. The second moment controlling it uses the Euclidean norm.

For simple symmetric walk and C > 0, the probability of reaching distance C√(j − i) or more from Sᵢ at any time from i through j is at most 1/C². This bound is independent of the dimension.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Tail bound for the maximum displacement of a simple symmetric walk” shares an internal proof step with “Tail bound for the maximum displacement of a centered walk with finite step variance”. The public counterpart is outside the dependency count.

“Tail bound for the maximum displacement of a simple symmetric walk” shares an internal proof step with “First and second moments of a simple symmetric step”. The public counterpart is outside the dependency count.

“Tail bound for the maximum displacement of a simple symmetric walk” uses “The simple symmetric step law”.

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

- [Theorem 2.23 · Tail bound for the maximum displacement of a centered walk with finite step variance](../results/DirectedPolymer.referenceWalk_maximal_displacement_le.md) · theorem · `DirectedPolymer.referenceWalk_maximal_displacement_le` · [map](DirectedPolymer.referenceWalk_maximal_displacement_le.md)
- [Theorem 2.25 · First and second moments of a simple symmetric step](../results/DirectedPolymer.simpleSymmetricStepDistribution_mean_and_second_moment.md) · theorem · `DirectedPolymer.simpleSymmetricStepDistribution_mean_and_second_moment` · [map](DirectedPolymer.simpleSymmetricStepDistribution_mean_and_second_moment.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
