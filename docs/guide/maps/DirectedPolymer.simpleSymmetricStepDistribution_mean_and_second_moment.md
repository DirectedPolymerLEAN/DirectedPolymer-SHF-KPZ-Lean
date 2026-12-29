# Theorem 2.25 · First and second moments of a simple symmetric step — dependency map

[Interactive map](DirectedPolymer.simpleSymmetricStepDistribution_mean_and_second_moment.html) · [Dependency data](DirectedPolymer.simpleSymmetricStepDistribution_mean_and_second_moment.json) · [Theorem 2.25 · First and second moments of a simple symmetric step](../results/DirectedPolymer.simpleSymmetricStepDistribution_mean_and_second_moment.md)

## Using the theorem

```lean
import DirectedPolymer.WalkBounds
#check DirectedPolymer.simpleSymmetricStepDistribution_mean_and_second_moment
```

One import loads the prerequisites. For the displacement bounds take i < j. The walk distance is the largest absolute coordinate difference. The second moment controlling it uses the Euclidean norm.

In every positive dimension, each coordinate of a simple symmetric step has mean zero and finite second moment. The sum of the coordinate second moments is one.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“First and second moments of a simple symmetric step” uses “The simple symmetric step law”.

“The simple symmetric step law” uses “Sites in the integer lattice”.

## All indexed dependencies (2)

### Named in the type

- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 1.15 · Simple symmetric increment law](../results/DirectedPolymer.simpleSymmetricStepDistribution.md) · definition · `DirectedPolymer.simpleSymmetricStepDistribution` · [map](DirectedPolymer.simpleSymmetricStepDistribution.md)

## Used by (8)

### Invariance principles and Brownian motion

- [Theorem 17.39 · Almost sure Brownian limit of infinite-volume polymer laws for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · theorem · `DirectedPolymer.simpleSymmetric_ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment` · [map](DirectedPolymer.simpleSymmetric_ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)
- [Theorem 17.38 · Almost sure Brownian limit of finite-volume polymer laws for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · theorem · `DirectedPolymer.simpleSymmetric_ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment` · [map](DirectedPolymer.simpleSymmetric_ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md)
- [Theorem 17.26 · Covariance for simple symmetric walk](../results/DirectedPolymer.simpleSymmetricStepDistribution_referenceWalkCovariance.md) · theorem · `DirectedPolymer.simpleSymmetricStepDistribution_referenceWalkCovariance` · [map](DirectedPolymer.simpleSymmetricStepDistribution_referenceWalkCovariance.md)
- [Theorem 17.27 · Donsker’s theorem for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_rescaledWalkPath_tendstoInDistribution.md) · theorem · `DirectedPolymer.simpleSymmetric_rescaledWalkPath_tendstoInDistribution` · [map](DirectedPolymer.simpleSymmetric_rescaledWalkPath_tendstoInDistribution.md)
- [Theorem 17.28 · Brownian limit of finite-volume polymer laws for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_polymerExpectation_rescaledWalkPath_brownian_limit.md) · theorem · `DirectedPolymer.simpleSymmetric_polymerExpectation_rescaledWalkPath_brownian_limit` · [map](DirectedPolymer.simpleSymmetric_polymerExpectation_rescaledWalkPath_brownian_limit.md)
- [Theorem 17.29 · Brownian limit of infinite-volume polymer laws for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md) · theorem · `DirectedPolymer.simpleSymmetric_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit` · [map](DirectedPolymer.simpleSymmetric_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md)

### Changes of measure and negative free energy

- [Theorem 19.32 · Weak disorder at the critical inverse temperature for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature.md) · theorem · `DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature` · [map](DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature.md)
- [Theorem 19.3 · Strong and very strong disorder for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md) · theorem · `DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg` · [map](DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md)

## Common internal steps outside the counts

- [Theorem 2.27 · Tail bound for displacement between two times for a simple symmetric walk](../results/DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le.md) · theorem · `DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le` · [map](DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le.md)
- [Theorem 2.26 · Tail bound for the maximum displacement of a simple symmetric walk](../results/DirectedPolymer.referenceWalk_maximal_displacement_simpleSymmetric_le.md) · theorem · `DirectedPolymer.referenceWalk_maximal_displacement_simpleSymmetric_le` · [map](DirectedPolymer.referenceWalk_maximal_displacement_simpleSymmetric_le.md)
- [Theorem 2.29 · Subgaussian bound for a simple symmetric step](../results/DirectedPolymer.simpleSymmetricStepDistribution_hasSubgaussianMGF.md) · theorem · `DirectedPolymer.simpleSymmetricStepDistribution_hasSubgaussianMGF` · [map](DirectedPolymer.simpleSymmetricStepDistribution_hasSubgaussianMGF.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
