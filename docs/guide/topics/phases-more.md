# Collision and entropy criteria

Distinguish the second-moment threshold from the critical inverse temperature for weak disorder. Check whether collisions are recurrent, compare entropies and examine the boundary for simple symmetric walk.

[Compare with the literature](../comparisons.html#topic-10) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Read in a browser](phases-more.html)

## Recurrence of collisions

[Definition 10.4 · Total variation under the one-site tilt](../results/DirectedPolymer.disorderTiltTotalVariationDistance.md) · [JSON](../results/DirectedPolymer.disorderTiltTotalVariationDistance.json)

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.disorderTiltTotalVariationDistance
```

[Definition 10.5 · Laplace transform of the collision count](../results/DirectedPolymer.referenceWalkCollisionLocalTimeLaplaceTransform.md) · [JSON](../results/DirectedPolymer.referenceWalkCollisionLocalTimeLaplaceTransform.json)

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.referenceWalkCollisionLocalTimeLaplaceTransform
```

[Theorem 10.1 · Recurrent collisions imply strong disorder for nonconstant disorder and admissible β ≠ 0](../results/DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top.md) · [JSON](../results/DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top.json)

```lean
import DirectedPolymer.Frozen.RecurrentCollisions.A2
#check DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top
```

[Theorem 10.6 · Simultaneous vanishing of the two critical inverse temperatures](../results/DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero.md) · [JSON](../results/DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero.json)

```lean
import DirectedPolymer.Frozen.RecurrentCollisions.A3
#check DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero
```

[Theorem 10.7 · Collision criterion for vanishing critical inverse temperatures](../results/DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top.md) · [JSON](../results/DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top.json)

```lean
import DirectedPolymer.Frozen.RecurrentCollisions.A4
#check DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top
```

[Theorem 10.8 · Affine dimension criterion for recurrent collisions with finite step variance](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_eq_top_iff_of_memLp.md) · [JSON](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_eq_top_iff_of_memLp.json)

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.referenceWalkCollisionGreenFunction_eq_top_iff_of_memLp
```

## Entropy and the size-biased law

[Definition 10.9 · Disorder mass at its essential supremum](../results/DirectedPolymer.disorderMassAtEssentialSupremum.md) · [JSON](../results/DirectedPolymer.disorderMassAtEssentialSupremum.json)

```lean
import DirectedPolymer.Frozen.EntropyCriteria.A3
#check DirectedPolymer.disorderMassAtEssentialSupremum
```

[Definition 10.10 · Entropy of the increment distribution](../results/DirectedPolymer.referenceWalkIncrementEntropy.md) · [JSON](../results/DirectedPolymer.referenceWalkIncrementEntropy.json)

```lean
import DirectedPolymer.Frozen.EntropyCriteria.A3
#check DirectedPolymer.referenceWalkIncrementEntropy
```

[Theorem 10.11 · Strong disorder and divergence in probability of Wₙ under size bias](../results/DirectedPolymer.strongDisorder_iff_sizeBiased_tail_tendsto_one.md) · [JSON](../results/DirectedPolymer.strongDisorder_iff_sizeBiased_tail_tendsto_one.json)

```lean
import DirectedPolymer.Frozen.EntropyCriteria.A3
#check DirectedPolymer.strongDisorder_iff_sizeBiased_tail_tendsto_one
```

[Theorem 10.2 · Entropy criterion for strong disorder](../results/DirectedPolymer.strongDisorder_of_incrementEntropy_lt_klDiv.md) · [JSON](../results/DirectedPolymer.strongDisorder_of_incrementEntropy_lt_klDiv.json)

```lean
import DirectedPolymer.Frozen.EntropyCriteria.B4
#check DirectedPolymer.strongDisorder_of_incrementEntropy_lt_klDiv
```

## The second-moment boundary

[Theorem 10.12 · Weak disorder from a uniform moment bound of order greater than one](../results/DirectedPolymer.weakDisorder_of_uniform_rpow_moment_bound.md) · [JSON](../results/DirectedPolymer.weakDisorder_of_uniform_rpow_moment_bound.json)

```lean
import DirectedPolymer.Frozen.HigherMoments.WeakDisorderCriterion
#check DirectedPolymer.weakDisorder_of_uniform_rpow_moment_bound
```

[Theorem 10.13 · A uniform moment bound of some order above one up to the L² boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_uniform_partition_moment_of_variance_mul_green_le_one.md) · [JSON](../results/DirectedPolymer.simpleSymmetric_uniform_partition_moment_of_variance_mul_green_le_one.json)

```lean
import DirectedPolymer.Frozen.HigherMoments.SimpleSymmetricCriticalMoment
#check DirectedPolymer.simpleSymmetric_uniform_partition_moment_of_variance_mul_green_le_one
```

[Theorem 10.14 · Necessary condition for strong disorder of simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_one_lt_variance_mul_green_of_strongDisorder.md) · [JSON](../results/DirectedPolymer.simpleSymmetric_one_lt_variance_mul_green_of_strongDisorder.json)

```lean
import DirectedPolymer.Frozen.HigherMoments.SimpleSymmetricStrongDisorderCondition
#check DirectedPolymer.simpleSymmetric_one_lt_variance_mul_green_of_strongDisorder
```

[Theorem 10.3 · Weak disorder up to the second-moment boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.md) · [JSON](../results/DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.json)

```lean
import DirectedPolymer.Frozen.HigherMoments.SimpleSymmetricWeakDisorder
#check DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one
```

## Related results from other topics

Each entry keeps its original number. Follow a title to read the assumptions and the full statement.

### Collisions and the two thresholds

- [Theorem 1.50 · Second-moment criterion via the meeting probability](../results/DirectedPolymer.normalizedPointToPlane_second_moment_iff_meeting_probability.md) · Paths and partition functions
- [Theorem 2.2 · Finite collision sum for simple symmetric walks in dimension at least three](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_simpleSymmetric_lt_top.md) · Random walks and collisions
- [Theorem 2.11 · Finite collision sum in affine dimension at least three](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_lt_top.md) · Random walks and collisions
- [Theorem 4.1 · Sharp second-moment criterion](../results/DirectedPolymer.normalizedPointToPlane_second_moment_limit_and_criterion.md) · Second moments and convergence
- [Definition 4.6 · Collision Green function](../results/DirectedPolymer.referenceWalkCollisionGreenFunction.md) · Second moments and convergence
- [Theorem 4.13 · Weak disorder under the second-moment condition](../results/DirectedPolymer.normalizedPointToPlane_second_moment_bound_and_weakDisorder.md) · Second moments and convergence
- [Theorem 5.3 · Collision bound at the second-moment threshold](../results/DirectedPolymer.l2CriticalInverseTemperature_endpoint.md) · Free energy and critical points
- [Theorem 5.44 · The second-moment threshold is at most the weak-disorder threshold](../results/DirectedPolymer.l2CriticalInverseTemperature_le_criticalInverseTemperature.md) · Free energy and critical points
- [Theorem 5.45 · Positivity criterion for the second-moment threshold](../results/DirectedPolymer.l2CriticalInverseTemperature_pos_iff.md) · Free energy and critical points
- [Theorem 5.46 · Positive thresholds in affine dimension at least three](../results/DirectedPolymer.criticalInverseTemperatures_pos_of_three_le_supportAffineDimension.md) · Free energy and critical points

### Strong disorder and negative free energy

- [Theorem 3.6 · Truncated mean criterion for strong disorder](../results/DirectedPolymer.strongDisorder_iff_tendsto_lintegral_min_one_zero.md) · Martingales and disorder phases
- [Theorem 19.29 · Negative normalized free energy in strong disorder when σ(β)² G > 1](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_strongDisorder_of_one_lt_variance_mul_green.md) · Changes of measure and negative free energy
- [Theorem 19.30 · Equivalence of strong and very strong disorder above the second-moment threshold](../results/DirectedPolymer.strongDisorder_iff_normalizedFreeEnergy_neg_of_l2CriticalInverseTemperature_lt.md) · Changes of measure and negative free energy

### Further reading

- [Theorem 12.1 · Weak disorder criterion via a uniform moment bound of order 1 < p < 2](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md) · Crossings and moments in weak disorder
- [Theorem 19.2 · For β ≥ 0, normalized free energy is negative exactly above the weak-disorder threshold](../results/DirectedPolymer.normalizedFreeEnergy_neg_iff_criticalInverseTemperature_lt.md) · Changes of measure and negative free energy
- [Theorem 13.1 · Mixed second moment for unequal durations](../results/DirectedPolymer.normalizedPointToPlane_mixed_second_moment.md) · Spatial covariance and meetings of two paths
