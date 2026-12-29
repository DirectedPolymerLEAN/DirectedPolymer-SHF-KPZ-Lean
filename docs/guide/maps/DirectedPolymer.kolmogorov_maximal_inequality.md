# Theorem 2.22 · Kolmogorov’s maximal inequality for vectors — dependency map

[Interactive map](DirectedPolymer.kolmogorov_maximal_inequality.html) · [Dependency data](DirectedPolymer.kolmogorov_maximal_inequality.json) · [Theorem 2.22 · Kolmogorov’s maximal inequality for vectors](../results/DirectedPolymer.kolmogorov_maximal_inequality.md)

## Using the theorem

```lean
import DirectedPolymer.WalkBounds
#check DirectedPolymer.kolmogorov_maximal_inequality
```

One import loads the prerequisites. For the displacement bounds take i < j. The walk distance is the largest absolute coordinate difference. The second moment controlling it uses the Euclidean norm.

For a finite sequence of independent centered square-integrable Euclidean vectors, the probability that some partial sum has Euclidean norm at least r > 0 is at most the sum of their second moments divided by r². Each second moment is the expected squared Euclidean norm. The vectors may have different laws.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

No path to or from another indexed declaration.

## All indexed dependencies (0)

No earlier indexed library dependency.

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 2.23 · Tail bound for the maximum displacement of a centered walk with finite step variance](../results/DirectedPolymer.referenceWalk_maximal_displacement_le.md) · theorem · `DirectedPolymer.referenceWalk_maximal_displacement_le` · [map](DirectedPolymer.referenceWalk_maximal_displacement_le.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
