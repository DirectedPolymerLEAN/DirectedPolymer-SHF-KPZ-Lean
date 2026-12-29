# Random walks and collisions

Find meeting probabilities, summability thresholds and bounds on the displacement of a walk.

[Compare with the literature](../comparisons.html#topic-2) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Read in a browser](walks.html)

## Difference walks and affine dimension

[Definition 2.4 · Increment law of the difference walk](../results/DirectedPolymer.differenceStepDistribution.md) · [JSON](../results/DirectedPolymer.differenceStepDistribution.json)

```lean
import DirectedPolymer.ReferenceWalk.Estimates
#check DirectedPolymer.differenceStepDistribution
```

[Definition 2.1 · Affine dimension of the step support](../results/DirectedPolymer.stepDistributionSupportAffineDimension.md) · [JSON](../results/DirectedPolymer.stepDistributionSupportAffineDimension.json)

```lean
import DirectedPolymer.ReferenceWalk.Estimates
#check DirectedPolymer.stepDistributionSupportAffineDimension
```

[Theorem 2.5 · Composition of reference walk transitions](../results/DirectedPolymer.referenceWalkTransitionProbability_concatenation.md) · [JSON](../results/DirectedPolymer.referenceWalkTransitionProbability_concatenation.json)

```lean
import DirectedPolymer.ReferenceWalk.Estimates
#check DirectedPolymer.referenceWalkTransitionProbability_concatenation
```

[Theorem 2.6 · Meeting probability via return at a fixed time](../results/DirectedPolymer.referenceWalkCollisionProbability_eq_difference_return_probability.md) · [JSON](../results/DirectedPolymer.referenceWalkCollisionProbability_eq_difference_return_probability.json)

```lean
import DirectedPolymer.ReferenceWalk.Estimates
#check DirectedPolymer.referenceWalkCollisionProbability_eq_difference_return_probability
```

[Theorem 2.7 · Meeting probability via even-time return for symmetric increments](../results/DirectedPolymer.referenceWalkCollisionProbability_eq_return_probability_of_symmetric.md) · [JSON](../results/DirectedPolymer.referenceWalkCollisionProbability_eq_return_probability_of_symmetric.json)

```lean
import DirectedPolymer.ReferenceWalk.Estimates
#check DirectedPolymer.referenceWalkCollisionProbability_eq_return_probability_of_symmetric
```

## Decay from the dimension of the support

[Theorem 2.8 · Transition bound in terms of affine dimension](../results/DirectedPolymer.referenceWalkTransitionProbability_upper.md) · [JSON](../results/DirectedPolymer.referenceWalkTransitionProbability_upper.json)

```lean
import DirectedPolymer.ReferenceWalk.Estimates
#check DirectedPolymer.referenceWalkTransitionProbability_upper
```

[Theorem 2.9 · Sufficient condition for summability of weighted collision probabilities](../results/DirectedPolymer.referenceWalkCollisionProbability_rpow_summable.md) · [JSON](../results/DirectedPolymer.referenceWalkCollisionProbability_rpow_summable.json)

```lean
import DirectedPolymer.ReferenceWalk.Estimates
#check DirectedPolymer.referenceWalkCollisionProbability_rpow_summable
```

[Theorem 2.10 · Positivity of the collision sum](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_pos.md) · [JSON](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_pos.json)

```lean
import DirectedPolymer.ReferenceWalk.Estimates
#check DirectedPolymer.referenceWalkCollisionGreenFunction_pos
```

[Theorem 2.11 · Finite collision sum in affine dimension at least three](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_lt_top.md) · [JSON](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_lt_top.json)

```lean
import DirectedPolymer.ReferenceWalk.Estimates
#check DirectedPolymer.referenceWalkCollisionGreenFunction_lt_top
```

[Theorem 2.12 · Finite time-weighted collision sum in affine dimension at least five](../results/DirectedPolymer.referenceWalkCollisionProbability_first_moment_summable.md) · [JSON](../results/DirectedPolymer.referenceWalkCollisionProbability_first_moment_summable.json)

```lean
import DirectedPolymer.ReferenceWalk.Estimates
#check DirectedPolymer.referenceWalkCollisionProbability_first_moment_summable
```

## Simple symmetric walk

[Theorem 2.13 · Affine dimension for simple symmetric walk](../results/DirectedPolymer.stepDistributionSupportAffineDimension_simpleSymmetric.md) · [JSON](../results/DirectedPolymer.stepDistributionSupportAffineDimension_simpleSymmetric.json)

```lean
import DirectedPolymer.ReferenceWalk.Estimates
#check DirectedPolymer.stepDistributionSupportAffineDimension_simpleSymmetric
```

[Theorem 2.14 · Meeting and even-time return for simple symmetric walk](../results/DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_eq_return_probability.md) · [JSON](../results/DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_eq_return_probability.json)

```lean
import DirectedPolymer.ReferenceWalk.Estimates
#check DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_eq_return_probability
```

[Theorem 2.15 · Transition bound for simple symmetric walk](../results/DirectedPolymer.referenceWalkTransitionProbability_simpleSymmetric_upper.md) · [JSON](../results/DirectedPolymer.referenceWalkTransitionProbability_simpleSymmetric_upper.json)

```lean
import DirectedPolymer.ReferenceWalk.Estimates
#check DirectedPolymer.referenceWalkTransitionProbability_simpleSymmetric_upper
```

[Theorem 2.16 · Weighted collision sum for simple symmetric walk](../results/DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_rpow_summable.md) · [JSON](../results/DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_rpow_summable.json)

```lean
import DirectedPolymer.ReferenceWalk.Estimates
#check DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_rpow_summable
```

[Theorem 2.2 · Finite collision sum for simple symmetric walks in dimension at least three](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_simpleSymmetric_lt_top.md) · [JSON](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_simpleSymmetric_lt_top.json)

```lean
import DirectedPolymer.ReferenceWalk.Estimates
#check DirectedPolymer.referenceWalkCollisionGreenFunction_simpleSymmetric_lt_top
```

[Theorem 2.17 · Finite time-weighted collision sum for simple symmetric walks in d ≥ 5](../results/DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_first_moment_summable.md) · [JSON](../results/DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_first_moment_summable.json)

```lean
import DirectedPolymer.ReferenceWalk.Estimates
#check DirectedPolymer.referenceWalkCollisionProbability_simpleSymmetric_first_moment_summable
```

## Lower bounds and exponential estimates

[Theorem 2.18 · Two-sided bounds on the probability of meeting at a fixed time](../results/DirectedPolymer.referenceWalkCollisionProbability_two_sided_of_memLp.md) · [JSON](../results/DirectedPolymer.referenceWalkCollisionProbability_two_sided_of_memLp.json)

```lean
import DirectedPolymer.ReferenceWalkExtensions
#check DirectedPolymer.referenceWalkCollisionProbability_two_sided_of_memLp
```

[Theorem 2.19 · Gaussian upper bound for transition probabilities](../results/DirectedPolymer.referenceWalkTransitionProbability_gaussian_upper.md) · [JSON](../results/DirectedPolymer.referenceWalkTransitionProbability_gaussian_upper.json)

```lean
import DirectedPolymer.ReferenceWalkExtensions
#check DirectedPolymer.referenceWalkTransitionProbability_gaussian_upper
```

[Theorem 2.20 · Exponential bound for the maximum displacement](../results/DirectedPolymer.referenceWalk_maximal_displacement_le_of_subgaussian.md) · [JSON](../results/DirectedPolymer.referenceWalk_maximal_displacement_le_of_subgaussian.json)

```lean
import DirectedPolymer.ReferenceWalkExtensions
#check DirectedPolymer.referenceWalk_maximal_displacement_le_of_subgaussian
```

## Cells and polynomial displacement bounds

[Definition 2.21 · Half-open lattice cells](../results/DirectedPolymer.coarseLatticeCell.md) · [JSON](../results/DirectedPolymer.coarseLatticeCell.json)

```lean
import DirectedPolymer.WalkBounds
#check DirectedPolymer.coarseLatticeCell
```

[Theorem 2.22 · Kolmogorov’s maximal inequality for vectors](../results/DirectedPolymer.kolmogorov_maximal_inequality.md) · [JSON](../results/DirectedPolymer.kolmogorov_maximal_inequality.json)

```lean
import DirectedPolymer.WalkBounds
#check DirectedPolymer.kolmogorov_maximal_inequality
```

[Theorem 2.23 · Tail bound for the maximum displacement of a centered walk with finite step variance](../results/DirectedPolymer.referenceWalk_maximal_displacement_le.md) · [JSON](../results/DirectedPolymer.referenceWalk_maximal_displacement_le.json)

```lean
import DirectedPolymer.WalkBounds
#check DirectedPolymer.referenceWalk_maximal_displacement_le
```

[Theorem 2.24 · Tail bound for displacement between two times for a centered walk with finite step variance](../results/DirectedPolymer.referenceWalk_displacement_le.md) · [JSON](../results/DirectedPolymer.referenceWalk_displacement_le.json)

```lean
import DirectedPolymer.WalkBounds
#check DirectedPolymer.referenceWalk_displacement_le
```

[Theorem 2.25 · First and second moments of a simple symmetric step](../results/DirectedPolymer.simpleSymmetricStepDistribution_mean_and_second_moment.md) · [JSON](../results/DirectedPolymer.simpleSymmetricStepDistribution_mean_and_second_moment.json)

```lean
import DirectedPolymer.WalkBounds
#check DirectedPolymer.simpleSymmetricStepDistribution_mean_and_second_moment
```

[Theorem 2.26 · Tail bound for the maximum displacement of a simple symmetric walk](../results/DirectedPolymer.referenceWalk_maximal_displacement_simpleSymmetric_le.md) · [JSON](../results/DirectedPolymer.referenceWalk_maximal_displacement_simpleSymmetric_le.json)

```lean
import DirectedPolymer.WalkBounds
#check DirectedPolymer.referenceWalk_maximal_displacement_simpleSymmetric_le
```

[Theorem 2.27 · Tail bound for displacement between two times for a simple symmetric walk](../results/DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le.md) · [JSON](../results/DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le.json)

```lean
import DirectedPolymer.WalkBounds
#check DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le
```

## Subgaussian displacements and distant cells

[Theorem 2.28 · Exponential bound for displacement between two times](../results/DirectedPolymer.referenceWalk_displacement_le_of_subgaussian.md) · [JSON](../results/DirectedPolymer.referenceWalk_displacement_le_of_subgaussian.json)

```lean
import DirectedPolymer.WalkBounds
#check DirectedPolymer.referenceWalk_displacement_le_of_subgaussian
```

[Theorem 2.29 · Subgaussian bound for a simple symmetric step](../results/DirectedPolymer.simpleSymmetricStepDistribution_hasSubgaussianMGF.md) · [JSON](../results/DirectedPolymer.simpleSymmetricStepDistribution_hasSubgaussianMGF.json)

```lean
import DirectedPolymer.WalkBounds
#check DirectedPolymer.simpleSymmetricStepDistribution_hasSubgaussianMGF
```

[Theorem 2.30 · Exponential displacement bound for simple symmetric walk](../results/DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le_exp.md) · [JSON](../results/DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le_exp.json)

```lean
import DirectedPolymer.WalkBounds
#check DirectedPolymer.referenceWalk_displacement_simpleSymmetric_le_exp
```

[Theorem 2.31 · Bound on the probability of ending in a specified cell](../results/DirectedPolymer.referenceWalk_probability_coarseLatticeCell_le.md) · [JSON](../results/DirectedPolymer.referenceWalk_probability_coarseLatticeCell_le.json)

```lean
import DirectedPolymer.WalkBounds
#check DirectedPolymer.referenceWalk_probability_coarseLatticeCell_le
```

[Theorem 2.32 · Uniform tail bound for powers of endpoint probabilities of distant cells](../results/DirectedPolymer.referenceWalk_coarseLatticeCell_fractional_moment_tail.md) · [JSON](../results/DirectedPolymer.referenceWalk_coarseLatticeCell_fractional_moment_tail.json)

```lean
import DirectedPolymer.WalkBounds
#check DirectedPolymer.referenceWalk_coarseLatticeCell_fractional_moment_tail
```

## Threshold for summability of weighted collision probabilities

[Theorem 2.3 · Summability of weighted collision probabilities](../results/DirectedPolymer.referenceWalkCollisionProbability_rpow_summable_iff_of_memLp.md) · [JSON](../results/DirectedPolymer.referenceWalkCollisionProbability_rpow_summable_iff_of_memLp.json)

```lean
import DirectedPolymer.WeightedCollisionSummability
#check DirectedPolymer.referenceWalkCollisionProbability_rpow_summable_iff_of_memLp
```

## Related results from other topics

Each entry keeps its original number. Follow a title to read the assumptions and the full statement.

### Returns and meetings of two walks

- [Definition 1.40 · First return probability at a fixed time](../results/DirectedPolymer.referenceWalkFirstReturnProbability.md) · Paths and partition functions
- [Definition 1.41 · Probability of return to the origin](../results/DirectedPolymer.referenceWalkReturnProbability.md) · Paths and partition functions
- [Definition 1.42 · Probability that two walks meet again](../results/DirectedPolymer.referenceWalkMeetingProbability.md) · Paths and partition functions
- [Theorem 1.43 · First return decomposition](../results/DirectedPolymer.referenceWalk_first_return_renewal.md) · Paths and partition functions
- [Theorem 1.44 · First meeting and first return of the difference walk](../results/DirectedPolymer.referenceWalkFirstReturnProbability_differenceStepDistribution.md) · Paths and partition functions
- [Theorem 1.45 · Meeting probability via the difference walk](../results/DirectedPolymer.referenceWalkMeetingProbability_eq_difference_return_probability.md) · Paths and partition functions
- [Theorem 1.46 · Meeting probability for simple symmetric walks](../results/DirectedPolymer.referenceWalkMeetingProbability_simpleSymmetric_eq_return_probability.md) · Paths and partition functions
- [Theorem 1.47 · Limiting tail probabilities for the number of meetings](../results/DirectedPolymer.tendsto_referenceWalk_collision_probabilities.md) · Paths and partition functions
- [Theorem 1.48 · Distribution of the total number of meetings](../results/DirectedPolymer.referenceWalk_total_collisions_geometric.md) · Paths and partition functions
- [Theorem 1.49 · Expected number of meetings from the probability of meeting again](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_eq_meeting_probability_div.md) · Paths and partition functions

### Collision counts and Green functions

- [Definition 4.4 · Collision count at positive times](../results/DirectedPolymer.pathCollisionLocalTime.md) · Second moments and convergence
- [Definition 4.5 · Meeting probability at a fixed time](../results/DirectedPolymer.referenceWalkCollisionProbability.md) · Second moments and convergence
- [Definition 4.6 · Collision Green function](../results/DirectedPolymer.referenceWalkCollisionGreenFunction.md) · Second moments and convergence
- [Theorem 4.8 · Meeting probability from transition probabilities](../results/DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq.md) · Second moments and convergence
- [Definition 10.5 · Laplace transform of the collision count](../results/DirectedPolymer.referenceWalkCollisionLocalTimeLaplaceTransform.md) · Collision and entropy criteria
- [Theorem 10.8 · Affine dimension criterion for recurrent collisions with finite step variance](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_eq_top_iff_of_memLp.md) · Collision and entropy criteria
- [Definition 13.4 · Meeting probability at a fixed time from two starting sites](../results/DirectedPolymer.referenceWalkCollisionProbabilityFromSites.md) · Spatial covariance and meetings of two paths
- [Definition 13.5 · Collision Green function for two starting sites](../results/DirectedPolymer.referenceWalkCollisionGreenFunctionFromSites.md) · Spatial covariance and meetings of two paths
- [Theorem 13.8 · Meeting probability via the transition law of the difference walk](../results/DirectedPolymer.referenceWalkCollisionProbabilityFromSites_identities_and_bound.md) · Spatial covariance and meetings of two paths
- [Definition 19.22 · Truncated collision Green function](../results/DirectedPolymer.truncatedCollisionGreenFunction.md) · Changes of measure and negative free energy
- [Theorem 19.23 · Identities for the truncated collision Green function](../results/DirectedPolymer.truncatedCollisionGreenFunction_identities.md) · Changes of measure and negative free energy

### Scaling limits of the reference walk

- [Definition 17.19 · Covariance matrix of a single increment](../results/DirectedPolymer.referenceWalkCovariance.md) · Invariance principles and Brownian motion
- [Theorem 17.22 · Finite-dimensional convergence of the rescaled walk](../results/DirectedPolymer.rescaledWalkPath_finiteDimensional_tendsto.md) · Invariance principles and Brownian motion
- [Theorem 17.23 · Tightness of the rescaled walk on continuous paths](../results/DirectedPolymer.rescaledWalkPath_isTightMeasureSet.md) · Invariance principles and Brownian motion
- [Theorem 17.25 · Donsker’s theorem for the centered reference walk](../results/DirectedPolymer.rescaledWalkPath_tendstoInDistribution.md) · Invariance principles and Brownian motion
- [Theorem 17.26 · Covariance for simple symmetric walk](../results/DirectedPolymer.simpleSymmetricStepDistribution_referenceWalkCovariance.md) · Invariance principles and Brownian motion
- [Theorem 17.27 · Donsker’s theorem for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_rescaledWalkPath_tendstoInDistribution.md) · Invariance principles and Brownian motion

### Further reading

- [Theorem 4.3 · Uniform second-moment bounds at small inverse temperature](../results/DirectedPolymer.normalizedPointToPlane_uniform_small_beta_and_weakDisorder.md) · Second moments and convergence
- [Theorem 4.22 · Two-sided power bounds for the mean squared error](../results/DirectedPolymer.normalizedPointToPlane_mean_square_error_two_sided_of_memLp.md) · Second moments and convergence
