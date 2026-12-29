# Theorem 17.25 · Donsker’s theorem for the centered reference walk — dependency map

[Interactive map](DirectedPolymer.rescaledWalkPath_tendstoInDistribution.html) · [Dependency data](DirectedPolymer.rescaledWalkPath_tendstoInDistribution.json) · [Theorem 17.25 · Donsker’s theorem for the centered reference walk](../results/DirectedPolymer.rescaledWalkPath_tendstoInDistribution.md)

## Using the theorem

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.rescaledWalkPath_tendstoInDistribution
```

One import loads the prerequisites. Use the stated covariance matrix for the definition of a Brownian law. For the invariance principle use a lattice step law with finite second moments in every coordinate.

For a fixed law of lattice increments with finite coordinate second moments, subtract the mean step, interpolate linearly and divide by √n. As n tends to infinity the path converges in distribution in the uniform topology to Brownian motion with the one-step covariance. The preceding existence and uniqueness result identifies the limiting law.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Donsker’s theorem for the centered reference walk” shares an internal proof step with “Tightness of the rescaled walk on continuous paths”. The public counterpart is outside the dependency count.

“Donsker’s theorem for the centered reference walk” shares an internal proof step with “The covariance matrix and the variance of a linear functional”. The public counterpart is outside the dependency count.

“Donsker’s theorem for the centered reference walk” uses “Centered path with linear interpolation and spatial scaling”.

The internal step shared with “Tightness of the rescaled walk on continuous paths” uses “Reference law on infinite sequences of increments”.

The internal step shared with “The covariance matrix and the variance of a linear functional” uses “Covariance matrix of a single increment”.

## All indexed dependencies (7)

### Named in the type

- [Definition 17.20 · Brownian motion with a prescribed covariance matrix](../results/DirectedPolymer.IsBrownianMotionLaw.md) · definition · `DirectedPolymer.IsBrownianMotionLaw` · [map](DirectedPolymer.IsBrownianMotionLaw.md)
- [Definition 17.5 · Centered and rescaled path with linear interpolation](../results/DirectedPolymer.rescaledWalkPath.md) · definition · `DirectedPolymer.rescaledWalkPath` · [map](DirectedPolymer.rescaledWalkPath.md)
- [Definition 17.19 · Covariance matrix of a single increment](../results/DirectedPolymer.referenceWalkCovariance.md) · definition · `DirectedPolymer.referenceWalkCovariance` · [map](DirectedPolymer.referenceWalkCovariance.md)
- [Definition 17.4 · Reference law on infinite sequences of increments](../results/DirectedPolymer.referenceWalkIncrementLaw.md) · definition · `DirectedPolymer.referenceWalkIncrementLaw` · [map](DirectedPolymer.referenceWalkIncrementLaw.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

### Additional ingredients in the proof

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Theorem 7.43 · Independence for disjoint coordinate sets](../results/DirectedPolymer.iIndepFun_of_disjoint_coordinate_sets.md) · theorem · `DirectedPolymer.iIndepFun_of_disjoint_coordinate_sets` · [map](DirectedPolymer.iIndepFun_of_disjoint_coordinate_sets.md)

## Used by (7)

### Invariance principles and Brownian motion

- [Theorem 17.32 · Brownian limit with vanishing mean of the maximal error over terminal times](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup.md) · theorem · `DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup` · [map](DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup.md)
- [Theorem 17.39 · Almost sure Brownian limit of infinite-volume polymer laws for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · theorem · `DirectedPolymer.simpleSymmetric_ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment` · [map](DirectedPolymer.simpleSymmetric_ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)
- [Theorem 17.38 · Almost sure Brownian limit of finite-volume polymer laws for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · theorem · `DirectedPolymer.simpleSymmetric_ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment` · [map](DirectedPolymer.simpleSymmetric_ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)
- [Theorem 17.34 · Almost sure Brownian limit of finite-volume polymer laws under a polynomial L¹ rate for Wₙ](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_rate.md) · theorem · `DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_rate` · [map](DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_rate.md)
- [Theorem 17.3 · Almost sure Brownian limit of finite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · theorem · `DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment` · [map](DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)
- [Theorem 17.37 · Almost sure Brownian limit of infinite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · theorem · `DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment` · [map](DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)
- [Theorem 17.35 · Almost sure Brownian limit of infinite-volume polymer laws under a polynomial L¹ rate for Wₙ](../results/DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_rate.md) · theorem · `DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_rate` · [map](DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_rate.md)

## Common internal steps outside the counts

- [Theorem 17.2 · Infinite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md) · theorem · `DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit` · [map](DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md)
- [Theorem 17.1 · Finite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit.md) · theorem · `DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit` · [map](DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit.md)
- [Theorem 17.21 · Variance of a linear functional of one increment](../results/DirectedPolymer.referenceWalkCovariance_posSemidef_and_variance.md) · theorem · `DirectedPolymer.referenceWalkCovariance_posSemidef_and_variance` · [map](DirectedPolymer.referenceWalkCovariance_posSemidef_and_variance.md)
- [Theorem 17.23 · Tightness of the rescaled walk on continuous paths](../results/DirectedPolymer.rescaledWalkPath_isTightMeasureSet.md) · theorem · `DirectedPolymer.rescaledWalkPath_isTightMeasureSet` · [map](DirectedPolymer.rescaledWalkPath_isTightMeasureSet.md)
- [Theorem 17.27 · Donsker’s theorem for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_rescaledWalkPath_tendstoInDistribution.md) · theorem · `DirectedPolymer.simpleSymmetric_rescaledWalkPath_tendstoInDistribution` · [map](DirectedPolymer.simpleSymmetric_rescaledWalkPath_tendstoInDistribution.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
