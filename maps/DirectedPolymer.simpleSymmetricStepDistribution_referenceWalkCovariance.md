# Theorem 17.26 · Covariance for simple symmetric walk — dependency map

[Interactive map](DirectedPolymer.simpleSymmetricStepDistribution_referenceWalkCovariance.html) · [Dependency data](DirectedPolymer.simpleSymmetricStepDistribution_referenceWalkCovariance.json) · [Theorem 17.26 · Covariance for simple symmetric walk](../results/DirectedPolymer.simpleSymmetricStepDistribution_referenceWalkCovariance.md)

## Using the theorem

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.simpleSymmetricStepDistribution_referenceWalkCovariance
```

One import loads the prerequisites. Use the stated covariance matrix for the definition of a Brownian law. For the invariance principle use a lattice step law with finite second moments in every coordinate.

For simple symmetric walk in any positive dimension d the one-step covariance matrix is the identity divided by d. Distinct coordinates are uncorrelated, although only one coordinate moves at each step.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Covariance for simple symmetric walk” uses “First and second moments of a simple symmetric step”.

“Covariance for simple symmetric walk” uses “Covariance matrix of a single increment”.

“First and second moments of a simple symmetric step” uses “The simple symmetric step law”.

“Covariance matrix of a single increment” uses “Sites in the integer lattice”.

## All indexed dependencies (4)

### Named in the type

- [Definition 17.19 · Covariance matrix of a single increment](../results/DirectedPolymer.referenceWalkCovariance.md) · definition · `DirectedPolymer.referenceWalkCovariance` · [map](DirectedPolymer.referenceWalkCovariance.md)
- [Theorem 2.25 · First and second moments of a simple symmetric step](../results/DirectedPolymer.simpleSymmetricStepDistribution_mean_and_second_moment.md) · theorem · `DirectedPolymer.simpleSymmetricStepDistribution_mean_and_second_moment` · [map](DirectedPolymer.simpleSymmetricStepDistribution_mean_and_second_moment.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 1.15 · Simple symmetric increment law](../results/DirectedPolymer.simpleSymmetricStepDistribution.md) · definition · `DirectedPolymer.simpleSymmetricStepDistribution` · [map](DirectedPolymer.simpleSymmetricStepDistribution.md)

## Used by (2)

### Invariance principles and Brownian motion

- [Theorem 17.39 · Almost sure Brownian limit of infinite-volume polymer laws for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · theorem · `DirectedPolymer.simpleSymmetric_ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment` · [map](DirectedPolymer.simpleSymmetric_ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)
- [Theorem 17.38 · Almost sure Brownian limit of finite-volume polymer laws for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · theorem · `DirectedPolymer.simpleSymmetric_ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment` · [map](DirectedPolymer.simpleSymmetric_ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)

## Common internal steps outside the counts

- [Theorem 17.27 · Donsker’s theorem for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_rescaledWalkPath_tendstoInDistribution.md) · theorem · `DirectedPolymer.simpleSymmetric_rescaledWalkPath_tendstoInDistribution` · [map](DirectedPolymer.simpleSymmetric_rescaledWalkPath_tendstoInDistribution.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
