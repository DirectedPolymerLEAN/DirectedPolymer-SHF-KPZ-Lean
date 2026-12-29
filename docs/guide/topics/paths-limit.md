# Invariance principles and Brownian motion

Choose finite or infinite volume. Compare convergence in probability over the environment with almost sure convergence. Check the centering, scale and topology.

[Compare with the literature](../comparisons.html#topic-17) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Read in a browser](paths-limit.html)

## The reference walk and functions of its increments

[Definition 17.4 · Reference law on infinite sequences of increments](../results/DirectedPolymer.referenceWalkIncrementLaw.md) · [JSON](../results/DirectedPolymer.referenceWalkIncrementLaw.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.referenceWalkIncrementLaw
```

[Definition 17.5 · Centered and rescaled path with linear interpolation](../results/DirectedPolymer.rescaledWalkPath.md) · [JSON](../results/DirectedPolymer.rescaledWalkPath.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.rescaledWalkPath
```

[Definition 17.6 · Weighted expectation of a function of the full increment sequence](../results/DirectedPolymer.weightedPathExpectation.md) · [JSON](../results/DirectedPolymer.weightedPathExpectation.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.weightedPathExpectation
```

[Definition 17.7 · Normalized weighted expectation of a function of the increments](../results/DirectedPolymer.polymerExpectation.md) · [JSON](../results/DirectedPolymer.polymerExpectation.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.polymerExpectation
```

## Replacing the initial increments

[Theorem 17.8 · Harris inequality on a countable product](../results/DirectedPolymer.integral_mul_ge_of_monotone_infinitePi.md) · [JSON](../results/DirectedPolymer.integral_mul_ge_of_monotone_infinitePi.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.integral_mul_ge_of_monotone_infinitePi
```

[Theorem 17.9 · Averaging a weighted path expectation over disorder](../results/DirectedPolymer.integrable_weightedPathExpectation_and_integral.md) · [JSON](../results/DirectedPolymer.integrable_weightedPathExpectation_and_integral.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.integrable_weightedPathExpectation_and_integral
```

[Theorem 17.10 · Monotonicity of the mean absolute change in weighted path expectations](../results/DirectedPolymer.weightedPathExpectation_increment_mono.md) · [JSON](../results/DirectedPolymer.weightedPathExpectation_increment_mono.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.weightedPathExpectation_increment_mono
```

[Theorem 17.11 · Probabilities of initial segments under the finite-volume polymer law](../results/DirectedPolymer.weightedPathExpectation_one_and_polymerExpectation_cylinder.md) · [JSON](../results/DirectedPolymer.weightedPathExpectation_one_and_polymerExpectation_cylinder.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.weightedPathExpectation_one_and_polymerExpectation_cylinder
```

[Theorem 17.12 · Error bound for replacing the first increments](../results/DirectedPolymer.abs_weightedPathExpectation_sub_mean_le.md) · [JSON](../results/DirectedPolymer.abs_weightedPathExpectation_sub_mean_le.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.abs_weightedPathExpectation_sub_mean_le
```

[Theorem 17.13 · Uniform comparison with the reference walk for future increments](../results/DirectedPolymer.polymerExpectation_future_increments_uniform.md) · [JSON](../results/DirectedPolymer.polymerExpectation_future_increments_uniform.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.polymerExpectation_future_increments_uniform
```

[Theorem 17.14 · Comparison of polymer and random walk expectations for functions insensitive to changes in the initial increments](../results/DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_uniform.md) · [JSON](../results/DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_uniform.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_uniform
```

## Transferring a limit law from the reference walk

[Theorem 17.15 · Transfer of convergence in law from the walk to finite-volume polymer measures](../results/DirectedPolymer.polymerExpectation_tendsto_of_referenceWalk.md) · [JSON](../results/DirectedPolymer.polymerExpectation_tendsto_of_referenceWalk.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.polymerExpectation_tendsto_of_referenceWalk
```

[Theorem 17.16 · Transfer of convergence in law from the walk to infinite-volume polymer measures](../results/DirectedPolymer.infiniteVolumePolymerExpectation_tendsto_of_referenceWalk.md) · [JSON](../results/DirectedPolymer.infiniteVolumePolymerExpectation_tendsto_of_referenceWalk.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.infiniteVolumePolymerExpectation_tendsto_of_referenceWalk
```

[Theorem 17.17 · Finite-volume path limit at a general spatial scale](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_tendsto.md) · [JSON](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_tendsto.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.polymerExpectation_rescaledWalkPath_tendsto
```

[Theorem 17.18 · Infinite-volume path limit at a general spatial scale](../results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_tendsto.md) · [JSON](../results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_tendsto.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_tendsto
```

## Donsker’s theorem for the walk

[Definition 17.19 · Covariance matrix of a single increment](../results/DirectedPolymer.referenceWalkCovariance.md) · [JSON](../results/DirectedPolymer.referenceWalkCovariance.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.referenceWalkCovariance
```

[Definition 17.20 · Brownian motion with a prescribed covariance matrix](../results/DirectedPolymer.IsBrownianMotionLaw.md) · [JSON](../results/DirectedPolymer.IsBrownianMotionLaw.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.IsBrownianMotionLaw
```

[Theorem 17.21 · Variance of a linear functional of one increment](../results/DirectedPolymer.referenceWalkCovariance_posSemidef_and_variance.md) · [JSON](../results/DirectedPolymer.referenceWalkCovariance_posSemidef_and_variance.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.referenceWalkCovariance_posSemidef_and_variance
```

[Theorem 17.22 · Finite-dimensional convergence of the rescaled walk](../results/DirectedPolymer.rescaledWalkPath_finiteDimensional_tendsto.md) · [JSON](../results/DirectedPolymer.rescaledWalkPath_finiteDimensional_tendsto.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.rescaledWalkPath_finiteDimensional_tendsto
```

[Theorem 17.23 · Tightness of the rescaled walk on continuous paths](../results/DirectedPolymer.rescaledWalkPath_isTightMeasureSet.md) · [JSON](../results/DirectedPolymer.rescaledWalkPath_isTightMeasureSet.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.rescaledWalkPath_isTightMeasureSet
```

[Theorem 17.24 · Existence and uniqueness of the Brownian limit law](../results/DirectedPolymer.existsUnique_brownianMotionLaw_referenceWalkCovariance.md) · [JSON](../results/DirectedPolymer.existsUnique_brownianMotionLaw_referenceWalkCovariance.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.existsUnique_brownianMotionLaw_referenceWalkCovariance
```

[Theorem 17.25 · Donsker’s theorem for the centered reference walk](../results/DirectedPolymer.rescaledWalkPath_tendstoInDistribution.md) · [JSON](../results/DirectedPolymer.rescaledWalkPath_tendstoInDistribution.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.rescaledWalkPath_tendstoInDistribution
```

[Theorem 17.26 · Covariance for simple symmetric walk](../results/DirectedPolymer.simpleSymmetricStepDistribution_referenceWalkCovariance.md) · [JSON](../results/DirectedPolymer.simpleSymmetricStepDistribution_referenceWalkCovariance.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.simpleSymmetricStepDistribution_referenceWalkCovariance
```

[Theorem 17.27 · Donsker’s theorem for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_rescaledWalkPath_tendstoInDistribution.md) · [JSON](../results/DirectedPolymer.simpleSymmetric_rescaledWalkPath_tendstoInDistribution.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.simpleSymmetric_rescaledWalkPath_tendstoInDistribution
```

## Brownian limits in weak disorder

[Theorem 17.1 · Finite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit.md) · [JSON](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit
```

[Theorem 17.2 · Infinite-volume invariance principle in mean under weak disorder](../results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md) · [JSON](../results/DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit
```

[Theorem 17.28 · Brownian limit of finite-volume polymer laws for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_polymerExpectation_rescaledWalkPath_brownian_limit.md) · [JSON](../results/DirectedPolymer.simpleSymmetric_polymerExpectation_rescaledWalkPath_brownian_limit.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.simpleSymmetric_polymerExpectation_rescaledWalkPath_brownian_limit
```

[Theorem 17.29 · Brownian limit of infinite-volume polymer laws for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.md) · [JSON](../results/DirectedPolymer.simpleSymmetric_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit.json)

```lean
import DirectedPolymer.Donsker
#check DirectedPolymer.simpleSymmetric_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit
```

## Maximal inequalities and almost sure convergence

[Theorem 17.30 · Maximal inequality for weighted expectations of a centered function of the increments](../results/DirectedPolymer.weightedPathExpectation_maximal_ineq.md) · [JSON](../results/DirectedPolymer.weightedPathExpectation_maximal_ineq.json)

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.weightedPathExpectation_maximal_ineq
```

[Theorem 17.31 · Vanishing expected supremum of the error in polymer expectations under weak disorder for bounded functions asymptotically insensitive in mean to initial increments](../results/DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_mean_sup.md) · [JSON](../results/DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_mean_sup.json)

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.polymerExpectation_sub_referenceWalk_tendsto_mean_sup
```

[Theorem 17.32 · Brownian limit with vanishing mean of the maximal error over terminal times](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup.md) · [JSON](../results/DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup.json)

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.polymerExpectation_rescaledWalkPath_brownian_limit_mean_sup
```

[Theorem 17.33 · Almost sure decay of the error in polymer expectations under summability assumptions](../results/DirectedPolymer.ae_polymerExpectation_sub_referenceWalk_of_summable.md) · [JSON](../results/DirectedPolymer.ae_polymerExpectation_sub_referenceWalk_of_summable.json)

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.ae_polymerExpectation_sub_referenceWalk_of_summable
```

## Almost sure Brownian limits

[Theorem 17.34 · Almost sure Brownian limit of finite-volume polymer laws under a polynomial L¹ rate for Wₙ](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_rate.md) · [JSON](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_rate.json)

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_rate
```

[Theorem 17.35 · Almost sure Brownian limit of infinite-volume polymer laws under a polynomial L¹ rate for Wₙ](../results/DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_rate.md) · [JSON](../results/DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_rate.json)

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_rate
```

[Theorem 17.36 · Rate of convergence in mean of Wₙ in the L² regime](../results/DirectedPolymer.normalizedPointToPlane_mean_abs_error_le_of_second_moment.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlane_mean_abs_error_le_of_second_moment.json)

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.normalizedPointToPlane_mean_abs_error_le_of_second_moment
```

[Theorem 17.3 · Almost sure Brownian limit of finite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · [JSON](../results/DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.json)

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment
```

[Theorem 17.37 · Almost sure Brownian limit of infinite-volume polymer laws in the L² regime](../results/DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · [JSON](../results/DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.json)

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment
```

[Theorem 17.38 · Almost sure Brownian limit of finite-volume polymer laws for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · [JSON](../results/DirectedPolymer.simpleSymmetric_ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.json)

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.simpleSymmetric_ae_polymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment
```

[Theorem 17.39 · Almost sure Brownian limit of infinite-volume polymer laws for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.md) · [JSON](../results/DirectedPolymer.simpleSymmetric_ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment.json)

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.simpleSymmetric_ae_infiniteVolumePolymerExpectation_rescaledWalkPath_brownian_limit_of_second_moment
```

## Related results from other topics

Each entry keeps its original number. Follow a title to read the assumptions and the full statement.

### Bounds on the reference walk

- [Theorem 2.22 · Kolmogorov’s maximal inequality for vectors](../results/DirectedPolymer.kolmogorov_maximal_inequality.md) · Random walks and collisions
- [Theorem 2.23 · Tail bound for the maximum displacement of a centered walk with finite step variance](../results/DirectedPolymer.referenceWalk_maximal_displacement_le.md) · Random walks and collisions
- [Theorem 2.24 · Tail bound for displacement between two times for a centered walk with finite step variance](../results/DirectedPolymer.referenceWalk_displacement_le.md) · Random walks and collisions
- [Theorem 2.25 · First and second moments of a simple symmetric step](../results/DirectedPolymer.simpleSymmetricStepDistribution_mean_and_second_moment.md) · Random walks and collisions
- [Theorem 2.26 · Tail bound for the maximum displacement of a simple symmetric walk](../results/DirectedPolymer.referenceWalk_maximal_displacement_simpleSymmetric_le.md) · Random walks and collisions
- [Theorem 2.27 · Tail bound for displacement between two times for a simple symmetric walk](../results/DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le.md) · Random walks and collisions

### Infinite paths and convergence on initial segments

- [Theorem 16.1 · Existence of the infinite-volume polymer measure](../results/DirectedPolymer.exists_infiniteVolumePolymerMeasure.md) · Infinite-volume polymer measures
- [Theorem 16.2 · Almost sure convergence in total variation on each fixed initial segment](../results/DirectedPolymer.ae_tendsto_polymerPrefixProbability_totalVariation.md) · Infinite-volume polymer measures
- [Theorem 16.3 · Convergence in mean in total variation, uniformly over initial segment lengths](../results/DirectedPolymer.polymerPrefixProbability_totalVariation_uniform.md) · Infinite-volume polymer measures
- [Theorem 16.11 · Consistency of infinite-volume initial segment probabilities](../results/DirectedPolymer.infiniteVolumePolymerPrefixProbability_consistent.md) · Infinite-volume polymer measures

### Further reading

- [Theorem 10.8 · Affine dimension criterion for recurrent collisions with finite step variance](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_eq_top_iff_of_memLp.md) · Collision and entropy criteria
