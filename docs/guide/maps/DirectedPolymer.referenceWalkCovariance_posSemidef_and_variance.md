# Theorem 17.21 · Variance of a linear functional of one increment — dependency map

[Interactive map](DirectedPolymer.referenceWalkCovariance_posSemidef_and_variance.html) · [Dependency data](DirectedPolymer.referenceWalkCovariance_posSemidef_and_variance.json) · [Theorem 17.21 · Variance of a linear functional of one increment](../results/DirectedPolymer.referenceWalkCovariance_posSemidef_and_variance.md)

## Using the theorem

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.referenceWalkCovariance_posSemidef_and_variance
```

One import loads the prerequisites. Use the stated covariance matrix for the definition of a Brownian law. For the invariance principle use a lattice step law with finite second moments in every coordinate.

With finite second moments in each coordinate, the covariance matrix of one increment is positive semidefinite. For every vector of coefficients, the variance of the corresponding linear combination of the coordinates is the quadratic form of this matrix.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“The covariance matrix and the variance of a linear functional” uses “Covariance matrix of a single increment”.

“Covariance matrix of a single increment” uses “Sites in the integer lattice”.

## All indexed dependencies (2)

### Named in the type

- [Definition 17.19 · Covariance matrix of a single increment](../results/DirectedPolymer.referenceWalkCovariance.md) · definition · `DirectedPolymer.referenceWalkCovariance` · [map](DirectedPolymer.referenceWalkCovariance.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 17.24 · Existence and uniqueness of the Brownian limit law](../results/DirectedPolymer.existsUnique_brownianMotionLaw_referenceWalkCovariance.md) · theorem · `DirectedPolymer.existsUnique_brownianMotionLaw_referenceWalkCovariance` · [map](DirectedPolymer.existsUnique_brownianMotionLaw_referenceWalkCovariance.md)
- [Theorem 17.22 · Finite-dimensional convergence of the rescaled walk](../results/DirectedPolymer.rescaledWalkPath_finiteDimensional_tendsto.md) · theorem · `DirectedPolymer.rescaledWalkPath_finiteDimensional_tendsto` · [map](DirectedPolymer.rescaledWalkPath_finiteDimensional_tendsto.md)
- [Theorem 17.25 · Donsker’s theorem for the centered reference walk](../results/DirectedPolymer.rescaledWalkPath_tendstoInDistribution.md) · theorem · `DirectedPolymer.rescaledWalkPath_tendstoInDistribution` · [map](DirectedPolymer.rescaledWalkPath_tendstoInDistribution.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
