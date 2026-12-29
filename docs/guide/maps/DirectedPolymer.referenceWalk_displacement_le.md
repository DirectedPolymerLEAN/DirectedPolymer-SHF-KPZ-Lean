# Theorem 2.24 · Tail bound for displacement between two times for a centered walk with finite step variance — dependency map

[Interactive map](DirectedPolymer.referenceWalk_displacement_le.html) · [Dependency data](DirectedPolymer.referenceWalk_displacement_le.json) · [Theorem 2.24 · Tail bound for displacement between two times for a centered walk with finite step variance](../results/DirectedPolymer.referenceWalk_displacement_le.md)

## Using the theorem

```lean
import DirectedPolymer.WalkBounds
#check DirectedPolymer.referenceWalk_displacement_le
```

One import loads the prerequisites. For the displacement bounds take i < j. The walk distance is the largest absolute coordinate difference. The second moment controlling it uses the Euclidean norm.

With centered steps and finite second moments, the probability that the distance from Sᵢ to Sⱼ is at least C√(j − i) is at most M/C² for C > 0. Here M is the expected squared Euclidean step length. Only the two chosen times enter the event.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Tail bound for displacement between two times for a centered walk with finite step variance” uses “Position at a specified time”.

“Tail bound for displacement between two times for a centered walk with finite step variance” shares an internal proof step with “Tail bound for the maximum displacement of a centered walk with finite step variance”. The public counterpart is outside the dependency count.

“Position at a specified time” uses “A finite sequence of increments”.

## All indexed dependencies (3)

### Named in the type

- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 2.27 · Tail bound for displacement between two times for a simple symmetric walk](../results/DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le.md) · theorem · `DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le` · [map](DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le.md)
- [Theorem 2.23 · Tail bound for the maximum displacement of a centered walk with finite step variance](../results/DirectedPolymer.referenceWalk_maximal_displacement_le.md) · theorem · `DirectedPolymer.referenceWalk_maximal_displacement_le` · [map](DirectedPolymer.referenceWalk_maximal_displacement_le.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
