# Theorem 17.22 · Finite-dimensional convergence of the rescaled walk — dependency map

[Interactive map](DirectedPolymer.rescaledWalkPath_finiteDimensional_tendsto.html) · [Dependency data](DirectedPolymer.rescaledWalkPath_finiteDimensional_tendsto.json) · [Theorem 17.22 · Finite-dimensional convergence of the rescaled walk](../results/DirectedPolymer.rescaledWalkPath_finiteDimensional_tendsto.md)

## Using the theorem

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.rescaledWalkPath_finiteDimensional_tendsto
```

One import loads the prerequisites. Use the stated covariance matrix for the definition of a Brownian law. For the invariance principle use a lattice step law with finite second moments in every coordinate.

With finite coordinate second moments, fix a finite list of observation times in [0,1]. As n grows, the positions of the centered, interpolated walk divided by √n converge jointly in distribution to a centered Gaussian vector. The covariance between coordinates i and j observed at s and t is min(s,t) times the covariance of those coordinates in one step. The matrix is positive semidefinite. Times may be unordered or repeated, and the list may be empty.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Convergence at finitely many observation times” shares an internal proof step with “The covariance matrix and the variance of a linear functional”. The public counterpart is outside the dependency count.

“Convergence at finitely many observation times” uses “Centered path with linear interpolation and spatial scaling”.

“Convergence at finitely many observation times” uses “Covariance matrix of a single increment”.

## All indexed dependencies (7)

### Named in the type

- [Definition 17.5 · Centered and rescaled path with linear interpolation](../results/DirectedPolymer.rescaledWalkPath.md) · definition · `DirectedPolymer.rescaledWalkPath` · [map](DirectedPolymer.rescaledWalkPath.md)
- [Definition 17.19 · Covariance matrix of a single increment](../results/DirectedPolymer.referenceWalkCovariance.md) · definition · `DirectedPolymer.referenceWalkCovariance` · [map](DirectedPolymer.referenceWalkCovariance.md)
- [Definition 17.4 · Reference law on infinite sequences of increments](../results/DirectedPolymer.referenceWalkIncrementLaw.md) · definition · `DirectedPolymer.referenceWalkIncrementLaw` · [map](DirectedPolymer.referenceWalkIncrementLaw.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Additional ingredients in the proof

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 17.20 · Brownian motion with a prescribed covariance matrix](../results/DirectedPolymer.IsBrownianMotionLaw.md) · definition · `DirectedPolymer.IsBrownianMotionLaw` · [map](DirectedPolymer.IsBrownianMotionLaw.md)
- [Theorem 7.43 · Independence for disjoint coordinate sets](../results/DirectedPolymer.iIndepFun_of_disjoint_coordinate_sets.md) · theorem · `DirectedPolymer.iIndepFun_of_disjoint_coordinate_sets` · [map](DirectedPolymer.iIndepFun_of_disjoint_coordinate_sets.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 17.21 · Variance of a linear functional of one increment](../results/DirectedPolymer.referenceWalkCovariance_posSemidef_and_variance.md) · theorem · `DirectedPolymer.referenceWalkCovariance_posSemidef_and_variance` · [map](DirectedPolymer.referenceWalkCovariance_posSemidef_and_variance.md)
- [Theorem 17.23 · Tightness of the rescaled walk on continuous paths](../results/DirectedPolymer.rescaledWalkPath_isTightMeasureSet.md) · theorem · `DirectedPolymer.rescaledWalkPath_isTightMeasureSet` · [map](DirectedPolymer.rescaledWalkPath_isTightMeasureSet.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
