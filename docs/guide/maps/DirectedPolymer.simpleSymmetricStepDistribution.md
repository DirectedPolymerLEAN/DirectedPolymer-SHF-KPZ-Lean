# Definition 1.15 · Simple symmetric increment law — dependency map

[Interactive map](DirectedPolymer.simpleSymmetricStepDistribution.html) · [Dependency data](DirectedPolymer.simpleSymmetricStepDistribution.json) · [Definition 1.15 · Simple symmetric increment law](../results/DirectedPolymer.simpleSymmetricStepDistribution.md)

## Using the definition

```lean
import DirectedPolymer.FiniteVolume
#check DirectedPolymer.simpleSymmetricStepDistribution
```

One import loads the prerequisites. A Gibbs factor uses a real field. The two finiteness results require a step distribution of finite support, without any integrability assumption on the environment.

The simple symmetric step law is uniform over the nearest neighbours of the origin.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“The simple symmetric step law” uses “Sites in the integer lattice”.

## All indexed dependencies (1)

### Named in the type

- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)

## Used by (24)

### Paths and partition functions

- [Theorem 1.46 · Meeting probability for simple symmetric walks](../results/DirectedPolymer.referenceWalkMeetingProbability_simpleSymmetric_eq_return_probability.md) · theorem · `DirectedPolymer.referenceWalkMeetingProbability_simpleSymmetric_eq_return_probability` · [map](DirectedPolymer.referenceWalkMeetingProbability_simpleSymmetric_eq_return_probability.md)

### Random walks and collisions

- [Theorem 2.13 · Affine dimension for simple symmetric walk](../results/DirectedPolymer.stepDistributionSupportAffineDimension_simpleSymmetric.md) · theorem · `DirectedPolymer.stepDistributionSupportAffineDimension_simpleSymmetric` · [map](DirectedPolymer.stepDistributionSupportAffineDimension_simpleSymmetric.md)
- [Theorem 2.27 · Tail bound for displacement between two times for a simple symmetric walk](../results/DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le.md) · theorem · `DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le` · [map](DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le.md)
- [Theorem 2.30 · Exponential displacement bound for simple symmetric walk](../results/DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le_exp.md) · theorem · `DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le_exp` · [map](DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le_exp.md)
- [Theorem 2.2 · Finite collision sum for simple symmetric walks in dimension at least three](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_simpleSymmetric_lt_top.md) · theorem · `DirectedPolymer.referenceWalkCollisionGreenFunction_simpleSymmetric_lt_top` · [map](DirectedPolymer.referenceWalkCollisionGreenFunction_simpleSymmetric_lt_top.md)
- [Theorem 2.17 · Finite time-weighted collision sum for simple symmetric walks in d ≥ 5](../results/DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_first_moment_summable.md) · theorem · `DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_first_moment_summable` · [map](DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_first_moment_summable.md)
- [Theorem 2.25 · First and second moments of a simple symmetric step](../results/DirectedPolymer.simpleSymmetricStepDistribution_mean_and_second_moment.md) · theorem · `DirectedPolymer.simpleSymmetricStepDistribution_mean_and_second_moment` · [map](DirectedPolymer.simpleSymmetricStepDistribution_mean_and_second_moment.md)
- [Theorem 2.26 · Tail bound for the maximum displacement of a simple symmetric walk](../results/DirectedPolymer.referenceWalk_maximal_displacement_simpleSymmetric_le.md) · theorem · `DirectedPolymer.referenceWalk_maximal_displacement_simpleSymmetric_le` · [map](DirectedPolymer.referenceWalk_maximal_displacement_simpleSymmetric_le.md)
- [Theorem 2.14 · Meeting and even-time return for simple symmetric walk](../results/DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_eq_return_probability.md) · theorem · `DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_eq_return_probability` · [map](DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_eq_return_probability.md)
- [Theorem 2.29 · Subgaussian bound for a simple symmetric step](../results/DirectedPolymer.simpleSymmetricStepDistribution_hasSubgaussianMGF.md) · theorem · `DirectedPolymer.simpleSymmetricStepDistribution_hasSubgaussianMGF` · [map](DirectedPolymer.simpleSymmetricStepDistribution_hasSubgaussianMGF.md)
- [Theorem 2.15 · Transition bound for simple symmetric walk](../results/DirectedPolymer.referenceWalkTransitionProbability_simpleSymmetric_upper.md) · theorem · `DirectedPolymer.referenceWalkTransitionProbability_simpleSymmetric_upper` · [map](DirectedPolymer.referenceWalkTransitionProbability_simpleSymmetric_upper.md)
- [Theorem 2.16 · Weighted collision sum for simple symmetric walk](../results/DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_rpow_summable.md) · theorem · `DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_rpow_summable` · [map](DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_rpow_summable.md)

### Changes of measure and coarse graining

- [Theorem 7.12 · Square-root moment bound from a short-block tail](../results/DirectedPolymer.exists_small_sqrt_moment_simpleSymmetric_of_logarithmic_short_block_tail.md) · theorem · `DirectedPolymer.exists_small_sqrt_moment_simpleSymmetric_of_logarithmic_short_block_tail` · [map](DirectedPolymer.exists_small_sqrt_moment_simpleSymmetric_of_logarithmic_short_block_tail.md)

### Collision and entropy criteria

- [Theorem 10.14 · Necessary condition for strong disorder of simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_one_lt_variance_mul_green_of_strongDisorder.md) · theorem · `DirectedPolymer.simpleSymmetric_one_lt_variance_mul_green_of_strongDisorder` · [map](DirectedPolymer.simpleSymmetric_one_lt_variance_mul_green_of_strongDisorder.md)
- [Theorem 10.13 · A uniform moment bound of some order above one up to the L² boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_uniform_partition_moment_of_variance_mul_green_le_one.md) · theorem · `DirectedPolymer.simpleSymmetric_uniform_partition_moment_of_variance_mul_green_le_one` · [map](DirectedPolymer.simpleSymmetric_uniform_partition_moment_of_variance_mul_green_le_one.md)
- [Theorem 10.3 · Weak disorder up to the second-moment boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.md) · theorem · `DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one` · [map](DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.md)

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

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
