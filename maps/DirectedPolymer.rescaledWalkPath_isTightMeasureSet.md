# Theorem 17.23 · Tightness of the rescaled walk on continuous paths — dependency map

[Interactive map](DirectedPolymer.rescaledWalkPath_isTightMeasureSet.html) · [Dependency data](DirectedPolymer.rescaledWalkPath_isTightMeasureSet.json) · [Theorem 17.23 · Tightness of the rescaled walk on continuous paths](../results/DirectedPolymer.rescaledWalkPath_isTightMeasureSet.md)

## Using the theorem

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.rescaledWalkPath_isTightMeasureSet
```

One import loads the prerequisites. Use the stated covariance matrix for the definition of a Brownian law. For the invariance principle use a lattice step law with finite second moments in every coordinate.

For a fixed step law with finite coordinate second moments, the laws of the centered paths rescaled by √n form a tight family in the uniform topology. For every ε > 0 a single compact set carries probability at least 1 − ε for every n.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Tightness of the rescaled walk on continuous paths” uses “Reference law on infinite sequences of increments”.

“Tightness of the rescaled walk on continuous paths” uses “Centered path with linear interpolation and spatial scaling”.

“Reference law on infinite sequences of increments” uses “Sites in the integer lattice”.

“Centered path with linear interpolation and spatial scaling” uses “Sites in the integer lattice”.

## All indexed dependencies (3)

### Named in the type

- [Definition 17.5 · Centered and rescaled path with linear interpolation](../results/DirectedPolymer.rescaledWalkPath.md) · definition · `DirectedPolymer.rescaledWalkPath` · [map](DirectedPolymer.rescaledWalkPath.md)
- [Definition 17.4 · Reference law on infinite sequences of increments](../results/DirectedPolymer.referenceWalkIncrementLaw.md) · definition · `DirectedPolymer.referenceWalkIncrementLaw` · [map](DirectedPolymer.referenceWalkIncrementLaw.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 17.24 · Existence and uniqueness of the Brownian limit law](../results/DirectedPolymer.existsUnique_brownianMotionLaw_referenceWalkCovariance.md) · theorem · `DirectedPolymer.existsUnique_brownianMotionLaw_referenceWalkCovariance` · [map](DirectedPolymer.existsUnique_brownianMotionLaw_referenceWalkCovariance.md)
- [Theorem 17.22 · Finite-dimensional convergence of the rescaled walk](../results/DirectedPolymer.rescaledWalkPath_finiteDimensional_tendsto.md) · theorem · `DirectedPolymer.rescaledWalkPath_finiteDimensional_tendsto` · [map](DirectedPolymer.rescaledWalkPath_finiteDimensional_tendsto.md)
- [Theorem 17.25 · Donsker’s theorem for the centered reference walk](../results/DirectedPolymer.rescaledWalkPath_tendstoInDistribution.md) · theorem · `DirectedPolymer.rescaledWalkPath_tendstoInDistribution` · [map](DirectedPolymer.rescaledWalkPath_tendstoInDistribution.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
