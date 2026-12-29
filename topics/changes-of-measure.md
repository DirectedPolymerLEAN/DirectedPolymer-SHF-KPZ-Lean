# Changes of measure and coarse graining

Estimate fractional moments, bias the field by a partition function or use a block estimate.

[Compare with the literature](../comparisons.html#topic-7) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Read in a browser](changes-of-measure.html)

## A block argument for negative free energy

[Theorem 7.4 · Normalized free energy bound from geometric bounds on moments](../results/DirectedPolymer.normalizedFreeEnergy_le_of_geometric_moment_bound.md) · [JSON](../results/DirectedPolymer.normalizedFreeEnergy_le_of_geometric_moment_bound.json)

```lean
import DirectedPolymer.CoarseGraining
#check DirectedPolymer.normalizedFreeEnergy_le_of_geometric_moment_bound
```

[Theorem 7.5 · Fractional moment iteration over a partition into cells](../results/DirectedPolymer.fractional_moment_bound_of_coarse_graining.md) · [JSON](../results/DirectedPolymer.fractional_moment_bound_of_coarse_graining.json)

```lean
import DirectedPolymer.CoarseGraining
#check DirectedPolymer.fractional_moment_bound_of_coarse_graining
```

[Theorem 7.6 · Weighted block criterion for negative normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction.md) · [JSON](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction.json)

```lean
import DirectedPolymer.CoarseGraining
#check DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction
```

## Fractional powers and weighting

[Theorem 7.1 · Fractional power of a finite sum](../results/DirectedPolymer.rpow_sum_abs_le_sum_rpow_abs.md) · [JSON](../results/DirectedPolymer.rpow_sum_abs_le_sum_rpow_abs.json)

```lean
import DirectedPolymer.FractionalMoments
#check DirectedPolymer.rpow_sum_abs_le_sum_rpow_abs
```

[Theorem 7.7 · Fractional power of a nonnegative infinite sum](../results/DirectedPolymer.rpow_tsum_le_tsum_rpow.md) · [JSON](../results/DirectedPolymer.rpow_tsum_le_tsum_rpow.json)

```lean
import DirectedPolymer.FractionalMoments
#check DirectedPolymer.rpow_tsum_le_tsum_rpow
```

[Theorem 7.8 · Hölder’s inequality with a change of measure](../results/DirectedPolymer.integrable_rpow_and_integral_rpow_le_change_of_measure.md) · [JSON](../results/DirectedPolymer.integrable_rpow_and_integral_rpow_le_change_of_measure.json)

```lean
import DirectedPolymer.FractionalMoments
#check DirectedPolymer.integrable_rpow_and_integral_rpow_le_change_of_measure
```

[Theorem 7.9 · Jensen’s inequality for fractional moments](../results/DirectedPolymer.integrable_rpow_and_integral_rpow_le.md) · [JSON](../results/DirectedPolymer.integrable_rpow_and_integral_rpow_le.json)

```lean
import DirectedPolymer.FractionalMoments
#check DirectedPolymer.integrable_rpow_and_integral_rpow_le
```

## Uniform recursive estimates

[Theorem 7.10 · Uniform bound for a convolution inequality](../results/DirectedPolymer.le_div_one_sub_tsum_of_renewal_convolution_inequality.md) · [JSON](../results/DirectedPolymer.le_div_one_sub_tsum_of_renewal_convolution_inequality.json)

```lean
import DirectedPolymer.FractionalMoments
#check DirectedPolymer.le_div_one_sub_tsum_of_renewal_convolution_inequality
```

[Theorem 7.11 · Uniform bound for a delayed recursion](../results/DirectedPolymer.le_div_one_sub_of_finite_block_recursion.md) · [JSON](../results/DirectedPolymer.le_div_one_sub_of_finite_block_recursion.json)

```lean
import DirectedPolymer.FractionalMoments
#check DirectedPolymer.le_div_one_sub_of_finite_block_recursion
```

## Short blocks and strict exceedance

[Theorem 7.12 · Square-root moment bound from a short-block tail](../results/DirectedPolymer.exists_small_sqrt_moment_simpleSymmetric_of_logarithmic_short_block_tail.md) · [JSON](../results/DirectedPolymer.exists_small_sqrt_moment_simpleSymmetric_of_logarithmic_short_block_tail.json)

```lean
import DirectedPolymer.Frozen.ShortBlockTails.SimpleSymmetricSquareRoot
#check DirectedPolymer.exists_small_sqrt_moment_simpleSymmetric_of_logarithmic_short_block_tail
```

[Definition 7.13 · Exceedance event over successive blocks](../results/DirectedPolymer.blockPartitionFunctionExceedanceEvent.md) · [JSON](../results/DirectedPolymer.blockPartitionFunctionExceedanceEvent.json)

```lean
import DirectedPolymer.RandomEnvironment.BlockPartitionFunctionExceedanceEvent
#check DirectedPolymer.blockPartitionFunctionExceedanceEvent
```

[Definition 7.14 · Logarithmic short-block tail condition](../results/DirectedPolymer.HasLogarithmicShortBlockTail.md) · [JSON](../results/DirectedPolymer.HasLogarithmicShortBlockTail.json)

```lean
import DirectedPolymer.RandomEnvironment.HasLogarithmicShortBlockTail
#check DirectedPolymer.HasLogarithmicShortBlockTail
```

## Bias by the partition function

[Definition 7.2 · Size bias by the normalized partition function](../results/DirectedPolymer.sizeBiasedDisorderMeasure.md) · [JSON](../results/DirectedPolymer.sizeBiasedDisorderMeasure.json)

```lean
import DirectedPolymer.SizeBiasedDisorder
#check DirectedPolymer.sizeBiasedDisorderMeasure
```

[Theorem 7.15 · Event probabilities under size bias](../results/DirectedPolymer.sizeBiasedDisorderMeasure_spec.md) · [JSON](../results/DirectedPolymer.sizeBiasedDisorderMeasure_spec.json)

```lean
import DirectedPolymer.SizeBiasedDisorder
#check DirectedPolymer.sizeBiasedDisorderMeasure_spec
```

[Theorem 7.16 · Size bias over an empty interval](../results/DirectedPolymer.sizeBiasedDisorderMeasure_self.md) · [JSON](../results/DirectedPolymer.sizeBiasedDisorderMeasure_self.json)

```lean
import DirectedPolymer.SizeBiasedDisorder
#check DirectedPolymer.sizeBiasedDisorderMeasure_self
```

[Theorem 7.17 · Nonnegative integrals under size bias](../results/DirectedPolymer.lintegral_sizeBiasedDisorderMeasure.md) · [JSON](../results/DirectedPolymer.lintegral_sizeBiasedDisorderMeasure.json)

```lean
import DirectedPolymer.SizeBiasedDisorder
#check DirectedPolymer.lintegral_sizeBiasedDisorderMeasure
```

[Theorem 7.18 · Integrability under size bias](../results/DirectedPolymer.integrable_sizeBiasedDisorderMeasure_iff.md) · [JSON](../results/DirectedPolymer.integrable_sizeBiasedDisorderMeasure_iff.json)

```lean
import DirectedPolymer.SizeBiasedDisorder
#check DirectedPolymer.integrable_sizeBiasedDisorderMeasure_iff
```

[Theorem 7.19 · Real expectations under size bias](../results/DirectedPolymer.integral_sizeBiasedDisorderMeasure.md) · [JSON](../results/DirectedPolymer.integral_sizeBiasedDisorderMeasure.json)

```lean
import DirectedPolymer.SizeBiasedDisorder
#check DirectedPolymer.integral_sizeBiasedDisorderMeasure
```

[Theorem 7.20 · Fractional moment of a density via an event](../results/DirectedPolymer.lintegral_rpow_le_of_withDensity_event.md) · [JSON](../results/DirectedPolymer.lintegral_rpow_le_of_withDensity_event.json)

```lean
import DirectedPolymer.SizeBiasedDisorder
#check DirectedPolymer.lintegral_rpow_le_of_withDensity_event
```

[Theorem 7.21 · Fractional moment bound for the normalized partition function via an event](../results/DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_sizeBiasedDisorderMeasure_event.md) · [JSON](../results/DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_sizeBiasedDisorderMeasure_event.json)

```lean
import DirectedPolymer.SizeBiasedDisorder
#check DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_sizeBiasedDisorderMeasure_event
```

## Joint law of paths and fields

[Definition 7.22 · Joint measure of the path and environment under size bias](../results/DirectedPolymer.sizeBiasedPathDisorderMeasure.md) · [JSON](../results/DirectedPolymer.sizeBiasedPathDisorderMeasure.json)

```lean
import DirectedPolymer.SizeBiasedPathDisorder
#check DirectedPolymer.sizeBiasedPathDisorderMeasure
```

[Theorem 7.23 · Environment marginal under size bias](../results/DirectedPolymer.sizeBiasedPathDisorderMeasure_map_snd.md) · [JSON](../results/DirectedPolymer.sizeBiasedPathDisorderMeasure_map_snd.json)

```lean
import DirectedPolymer.SizeBiasedPathDisorder
#check DirectedPolymer.sizeBiasedPathDisorderMeasure_map_snd
```

[Theorem 7.24 · Path marginal under size bias](../results/DirectedPolymer.sizeBiasedPathDisorderMeasure_spec.md) · [JSON](../results/DirectedPolymer.sizeBiasedPathDisorderMeasure_spec.json)

```lean
import DirectedPolymer.SizeBiasedPathDisorder
#check DirectedPolymer.sizeBiasedPathDisorderMeasure_spec
```

## Replacement along a distinguished path

[Definition 7.25 · Sites visited by the distinguished path](../results/DirectedPolymer.spineSites.md) · [JSON](../results/DirectedPolymer.spineSites.json)

```lean
import DirectedPolymer.Spine
#check DirectedPolymer.spineSites
```

[Definition 7.26 · Tilting the field along a fixed path](../results/DirectedPolymer.pathTiltedDisorderMeasure.md) · [JSON](../results/DirectedPolymer.pathTiltedDisorderMeasure.json)

```lean
import DirectedPolymer.Spine
#check DirectedPolymer.pathTiltedDisorderMeasure
```

[Definition 7.27 · Replacing the field along the distinguished path](../results/DirectedPolymer.spineEnvironment.md) · [JSON](../results/DirectedPolymer.spineEnvironment.json)

```lean
import DirectedPolymer.Spine
#check DirectedPolymer.spineEnvironment
```

[Definition 7.28 · A block viewed from the current path position](../results/DirectedPolymer.spineBlock.md) · [JSON](../results/DirectedPolymer.spineBlock.json)

```lean
import DirectedPolymer.Spine
#check DirectedPolymer.spineBlock
```

[Theorem 7.29 · Joint mass of a path and a disorder event under size bias](../results/DirectedPolymer.sizeBiasedPathDisorderMeasure_apply_singleton_prod.md) · [JSON](../results/DirectedPolymer.sizeBiasedPathDisorderMeasure_apply_singleton_prod.json)

```lean
import DirectedPolymer.Spine
#check DirectedPolymer.sizeBiasedPathDisorderMeasure_apply_singleton_prod
```

[Theorem 7.30 · Independence of site variables under a path tilt](../results/DirectedPolymer.pathTiltedDisorderMeasure_spec.md) · [JSON](../results/DirectedPolymer.pathTiltedDisorderMeasure_spec.json)

```lean
import DirectedPolymer.Spine
#check DirectedPolymer.pathTiltedDisorderMeasure_spec
```

[Theorem 7.31 · Joint law by replacement along the path](../results/DirectedPolymer.sizeBiasedPathDisorderMeasure_spine_representation.md) · [JSON](../results/DirectedPolymer.sizeBiasedPathDisorderMeasure_spine_representation.json)

```lean
import DirectedPolymer.Spine
#check DirectedPolymer.sizeBiasedPathDisorderMeasure_spine_representation
```

[Theorem 7.32 · Size-biased field by replacement along the path](../results/DirectedPolymer.sizeBiasedDisorderMeasure_spine_representation.md) · [JSON](../results/DirectedPolymer.sizeBiasedDisorderMeasure_spine_representation.json)

```lean
import DirectedPolymer.Spine
#check DirectedPolymer.sizeBiasedDisorderMeasure_spine_representation
```

## Blocks along the path

[Theorem 7.33 · Independence of disjoint blocks along the path](../results/DirectedPolymer.iIndepFun_and_identDistrib_spineBlock.md) · [JSON](../results/DirectedPolymer.iIndepFun_and_identDistrib_spineBlock.json)

```lean
import DirectedPolymer.Spine
#check DirectedPolymer.iIndepFun_and_identDistrib_spineBlock
```

[Theorem 7.34 · Independence of block partition functions along a path](../results/DirectedPolymer.iIndepFun_and_identDistrib_partitionFunction_along_spine.md) · [JSON](../results/DirectedPolymer.iIndepFun_and_identDistrib_partitionFunction_along_spine.json)

```lean
import DirectedPolymer.Spine
#check DirectedPolymer.iIndepFun_and_identDistrib_partitionFunction_along_spine
```

[Theorem 7.35 · Probability that no block partition function exceeds a threshold along the distinguished path](../results/DirectedPolymer.probability_all_partitionFunctions_along_spine_le.md) · [JSON](../results/DirectedPolymer.probability_all_partitionFunctions_along_spine_le.json)

```lean
import DirectedPolymer.Spine
#check DirectedPolymer.probability_all_partitionFunctions_along_spine_le
```

## Repeated trials and missed targets

[Theorem 7.36 · Probability of no success in independent trials](../results/DirectedPolymer.probability_no_success_eq_prod.md) · [JSON](../results/DirectedPolymer.probability_no_success_eq_prod.json)

```lean
import DirectedPolymer.Spine
#check DirectedPolymer.probability_no_success_eq_prod
```

[Theorem 7.37 · Exponential bound for failure of all trials](../results/DirectedPolymer.probability_no_success_le_exp_neg_sum.md) · [JSON](../results/DirectedPolymer.probability_no_success_le_exp_neg_sum.json)

```lean
import DirectedPolymer.Spine
#check DirectedPolymer.probability_no_success_le_exp_neg_sum
```

[Theorem 7.38 · Failure bound under a common lower bound on success](../results/DirectedPolymer.probability_no_success_le_pow_and_exp.md) · [JSON](../results/DirectedPolymer.probability_no_success_le_pow_and_exp.json)

```lean
import DirectedPolymer.Spine
#check DirectedPolymer.probability_no_success_le_pow_and_exp
```

[Theorem 7.39 · Bound on the probability of missing a target](../results/DirectedPolymer.probability_some_target_missed_le_card_mul_exp.md) · [JSON](../results/DirectedPolymer.probability_some_target_missed_le_card_mul_exp.json)

```lean
import DirectedPolymer.Spine
#check DirectedPolymer.probability_some_target_missed_le_card_mul_exp
```

[Theorem 7.40 · Probability of missing at least one target with a common set of independent samples](../results/DirectedPolymer.probability_some_target_missed_by_independent_samples.md) · [JSON](../results/DirectedPolymer.probability_some_target_missed_by_independent_samples.json)

```lean
import DirectedPolymer.Spine
#check DirectedPolymer.probability_some_target_missed_by_independent_samples
```

## Restrictions of a tilted field

[Theorem 7.41 · Marginal law of a tilted environment](../results/DirectedPolymer.identDistrib_restrict_finite_environment_tilt.md) · [JSON](../results/DirectedPolymer.identDistrib_restrict_finite_environment_tilt.json)

```lean
import DirectedPolymer.TiltedBlocksAndDisorder
#check DirectedPolymer.identDistrib_restrict_finite_environment_tilt
```

[Theorem 7.42 · Marginal law under a tilt along a path](../results/DirectedPolymer.identDistrib_block_pathTiltedDisorderMeasure.md) · [JSON](../results/DirectedPolymer.identDistrib_block_pathTiltedDisorderMeasure.json)

```lean
import DirectedPolymer.TiltedBlocksAndDisorder
#check DirectedPolymer.identDistrib_block_pathTiltedDisorderMeasure
```

[Theorem 7.43 · Independence for disjoint coordinate sets](../results/DirectedPolymer.iIndepFun_of_disjoint_coordinate_sets.md) · [JSON](../results/DirectedPolymer.iIndepFun_of_disjoint_coordinate_sets.json)

```lean
import DirectedPolymer.TiltedBlocksAndDisorder
#check DirectedPolymer.iIndepFun_of_disjoint_coordinate_sets
```

## Using the sign of free energy

[Theorem 7.44 · Weak disorder implies zero normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_eq_zero_of_weakDisorder.md) · [JSON](../results/DirectedPolymer.normalizedFreeEnergy_eq_zero_of_weakDisorder.json)

```lean
import DirectedPolymer.TiltedBlocksAndDisorder
#check DirectedPolymer.normalizedFreeEnergy_eq_zero_of_weakDisorder
```

[Theorem 7.3 · Negative normalized free energy implies strong disorder](../results/DirectedPolymer.strongDisorder_of_normalizedFreeEnergy_neg.md) · [JSON](../results/DirectedPolymer.strongDisorder_of_normalizedFreeEnergy_neg.json)

```lean
import DirectedPolymer.TiltedBlocksAndDisorder
#check DirectedPolymer.strongDisorder_of_normalizedFreeEnergy_neg
```

## Related results from other topics

Each entry keeps its original number. Follow a title to read the assumptions and the full statement.

### Exponential tilting and the cost of a change of measure

- [Definition 5.4 · Density for a finite exponential tilt](../results/DirectedPolymer.finiteEnvironmentTiltDensity.md) · Free energy and critical points
- [Theorem 5.5 · Mean of the product density for exponential tilting](../results/DirectedPolymer.integrable_finiteEnvironmentTiltDensity_and_integral_eq_one.md) · Free energy and critical points
- [Theorem 5.6 · Probability measure under a finite exponential tilt](../results/DirectedPolymer.finite_environment_tilt_eq_withDensity_and_isProbabilityMeasure.md) · Free energy and critical points
- [Theorem 5.7 · Independence and one-site laws after tilting](../results/DirectedPolymer.iIndepFun_and_identDistrib_finite_environment_tilt.md) · Free energy and critical points
- [Theorem 5.8 · Moments of the product density for exponential tilting](../results/DirectedPolymer.integrable_finiteEnvironmentTiltDensity_rpow_and_integral_eq.md) · Free energy and critical points
- [Theorem 5.9 · Exponential bound on the cost of small tilts](../results/DirectedPolymer.exists_uniform_finite_environment_tilt_cost_bound.md) · Free energy and critical points
- [Theorem 5.10 · Bounding a fractional moment under the original law by a change of measure](../results/DirectedPolymer.integrable_rpow_and_integral_rpow_le_finite_environment_tilt.md) · Free energy and critical points
- [Definition 10.4 · Total variation under the one-site tilt](../results/DirectedPolymer.disorderTiltTotalVariationDistance.md) · Collision and entropy criteria

### Size bias and fractional moments

- [Theorem 3.25 · Maximal and fractional moments in strong disorder](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_strong_disorder_consequences.md) · Martingales and disorder phases
- [Theorem 5.27 · Negative normalized free energy from fractional moments of point-to-point partition functions](../results/DirectedPolymer.normalized_free_energy_neg_of_endpoint_fractional_moment_sum_lt_one.md) · Free energy and critical points
- [Theorem 10.11 · Strong disorder and divergence in probability of Wₙ under size bias](../results/DirectedPolymer.strongDisorder_iff_sizeBiased_tail_tendsto_one.md) · Collision and entropy criteria
- [Theorem 19.4 · Pathwise representation of size bias](../results/DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_eq_tsum_pathTiltedDisorderMeasure.md) · Changes of measure and negative free energy
- [Theorem 19.5 · Restricting a path tilt to a finite block](../results/DirectedPolymer.lintegral_pathTiltedDisorderMeasure_eq_lintegral_block_tilt.md) · Changes of measure and negative free energy
- [Theorem 19.6 · Separating good and exceptional paths under a tilt](../results/DirectedPolymer.lintegral_mul_normalizedPointToPlanePartitionFunction_le_of_good_paths.md) · Changes of measure and negative free energy
- [Theorem 19.9 · Lower bound on event mass under a change of measure](../results/DirectedPolymer.mul_measure_le_withDensity_of_le_on.md) · Changes of measure and negative free energy
- [Theorem 19.10 · Tail probabilities under size bias](../results/DirectedPolymer.mul_probability_lt_normalizedPointToPlanePartitionFunction_le_sizeBiasedDisorderMeasure.md) · Changes of measure and negative free energy
- [Theorem 19.13 · Fractional moment bound from a block event](../results/DirectedPolymer.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_block_tail.md) · Changes of measure and negative free energy
- [Theorem 19.14 · Decay of fractional moments from a short-block tail bound](../results/DirectedPolymer.tendsto_mul_integral_rpow_of_logarithmic_short_block_tail.md) · Changes of measure and negative free energy

### Partitioning space into cells

- [Definition 2.21 · Half-open lattice cells](../results/DirectedPolymer.coarseLatticeCell.md) · Random walks and collisions
- [Theorem 2.31 · Bound on the probability of ending in a specified cell](../results/DirectedPolymer.referenceWalk_probability_coarseLatticeCell_le.md) · Random walks and collisions
- [Theorem 2.32 · Uniform tail bound for powers of endpoint probabilities of distant cells](../results/DirectedPolymer.referenceWalk_coarseLatticeCell_fractional_moment_tail.md) · Random walks and collisions
- [Theorem 19.7 · Weighted criterion for negative free energy on one starting cell](../results/DirectedPolymer.normalizedFreeEnergy_neg_of_small_weighted_pointToPlanePartitionFunction_one_cell.md) · Changes of measure and negative free energy

### Further reading

- [Definition 3.13 · Strong disorder](../results/DirectedPolymer.StrongDisorder.md) · Martingales and disorder phases
- [Definition 5.1 · Normalized limiting free energy](../results/DirectedPolymer.normalizedFreeEnergy.md) · Free energy and critical points
