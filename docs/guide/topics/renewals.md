# Renewal equations and second moments

Work with positive gaps, renewal masses, counts, Laplace transforms and renewal inequalities.

[Compare with the literature](../comparisons.html#topic-9) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Read in a browser](renewals.html)

## Weights over successive gaps

[Definition 9.4 · Convolution with a prescribed number of gaps](../results/DirectedPolymer.renewalKernelConvolution.md) · [JSON](../results/DirectedPolymer.renewalKernelConvolution.json)

```lean
import DirectedPolymer.Renewal
#check DirectedPolymer.renewalKernelConvolution
```

[Theorem 9.5 · Effect of exponential tilting on convolution](../results/DirectedPolymer.renewalKernelConvolution_exp_tilt.md) · [JSON](../results/DirectedPolymer.renewalKernelConvolution_exp_tilt.json)

```lean
import DirectedPolymer.Renewal
#check DirectedPolymer.renewalKernelConvolution_exp_tilt
```

## Renewal mass and tilting

[Definition 9.1 · Renewal mass between two times](../results/DirectedPolymer.renewalMassFunction.md) · [JSON](../results/DirectedPolymer.renewalMassFunction.json)

```lean
import DirectedPolymer.Renewal.BasicEstimates
#check DirectedPolymer.renewalMassFunction
```

[Definition 9.6 · Normalization of exponentially tilted gap weights](../results/DirectedPolymer.exponentiallyTiltedRenewalKernel.md) · [JSON](../results/DirectedPolymer.exponentiallyTiltedRenewalKernel.json)

```lean
import DirectedPolymer.Renewal.BasicEstimates
#check DirectedPolymer.exponentiallyTiltedRenewalKernel
```

[Theorem 9.7 · Nonnegative convolution powers](../results/DirectedPolymer.renewalKernelConvolution_nonneg.md) · [JSON](../results/DirectedPolymer.renewalKernelConvolution_nonneg.json)

```lean
import DirectedPolymer.Renewal.BasicEstimates
#check DirectedPolymer.renewalKernelConvolution_nonneg
```

[Theorem 9.8 · Comparison of convolution powers](../results/DirectedPolymer.renewalKernelConvolution_mono.md) · [JSON](../results/DirectedPolymer.renewalKernelConvolution_mono.json)

```lean
import DirectedPolymer.Renewal.BasicEstimates
#check DirectedPolymer.renewalKernelConvolution_mono
```

[Theorem 9.9 · Total mass of a convolution power](../results/DirectedPolymer.renewalKernelConvolution_summable_and_tsum.md) · [JSON](../results/DirectedPolymer.renewalKernelConvolution_summable_and_tsum.json)

```lean
import DirectedPolymer.Renewal.BasicEstimates
#check DirectedPolymer.renewalKernelConvolution_summable_and_tsum
```

[Theorem 9.10 · Summability under a nonpositive tilt](../results/DirectedPolymer.summable_and_pos_exponentiallyTiltedRenewalWeights_of_nonpos.md) · [JSON](../results/DirectedPolymer.summable_and_pos_exponentiallyTiltedRenewalWeights_of_nonpos.json)

```lean
import DirectedPolymer.Renewal.BasicEstimates
#check DirectedPolymer.summable_and_pos_exponentiallyTiltedRenewalWeights_of_nonpos
```

[Theorem 9.11 · Total mass of the normalized tilted kernel](../results/DirectedPolymer.exponentiallyTiltedRenewalKernel_nonneg_summable_and_tsum.md) · [JSON](../results/DirectedPolymer.exponentiallyTiltedRenewalKernel_nonneg_summable_and_tsum.json)

```lean
import DirectedPolymer.Renewal.BasicEstimates
#check DirectedPolymer.exponentiallyTiltedRenewalKernel_nonneg_summable_and_tsum
```

[Theorem 9.12 · Renewal mass bounds for kernels with row sums at most one](../results/DirectedPolymer.renewalMassFunction_nonneg_and_le_one.md) · [JSON](../results/DirectedPolymer.renewalMassFunction_nonneg_and_le_one.json)

```lean
import DirectedPolymer.Renewal.BasicEstimates
#check DirectedPolymer.renewalMassFunction_nonneg_and_le_one
```

[Theorem 9.2 · Total renewal mass for a defective renewal law](../results/DirectedPolymer.renewalMassFunction_summable_and_tsum_of_tsum_lt_one.md) · [JSON](../results/DirectedPolymer.renewalMassFunction_summable_and_tsum_of_tsum_lt_one.json)

```lean
import DirectedPolymer.Renewal.BasicEstimates
#check DirectedPolymer.renewalMassFunction_summable_and_tsum_of_tsum_lt_one
```

## Counting renewals

[Definition 9.13 · Number of positive renewal times](../results/DirectedPolymer.renewalCount.md) · [JSON](../results/DirectedPolymer.renewalCount.json)

```lean
import DirectedPolymer.Renewal.Counts
#check DirectedPolymer.renewalCount
```

[Definition 9.3 · Laplace transform of the renewal count](../results/DirectedPolymer.renewalCountLaplaceTransform.md) · [JSON](../results/DirectedPolymer.renewalCountLaplaceTransform.json)

```lean
import DirectedPolymer.Renewal.Counts
#check DirectedPolymer.renewalCountLaplaceTransform
```

[Theorem 9.14 · Renewal count bounded by the time horizon](../results/DirectedPolymer.renewalCount_le_horizon.md) · [JSON](../results/DirectedPolymer.renewalCount_le_horizon.json)

```lean
import DirectedPolymer.Renewal.Counts
#check DirectedPolymer.renewalCount_le_horizon
```

[Theorem 9.15 · Renewal count transform at zero time or zero penalty](../results/DirectedPolymer.renewalCountLaplaceTransform_initial_values.md) · [JSON](../results/DirectedPolymer.renewalCountLaplaceTransform_initial_values.json)

```lean
import DirectedPolymer.Renewal.Counts
#check DirectedPolymer.renewalCountLaplaceTransform_initial_values
```

[Theorem 9.16 · Bounds on the renewal count transform](../results/DirectedPolymer.renewalCountLaplaceTransform_pos_and_le_one.md) · [JSON](../results/DirectedPolymer.renewalCountLaplaceTransform_pos_and_le_one.json)

```lean
import DirectedPolymer.Renewal.Counts
#check DirectedPolymer.renewalCountLaplaceTransform_pos_and_le_one
```

[Theorem 9.17 · Monotonicity of the renewal count transform in time](../results/DirectedPolymer.renewalCountLaplaceTransform_antitone_horizon.md) · [JSON](../results/DirectedPolymer.renewalCountLaplaceTransform_antitone_horizon.json)

```lean
import DirectedPolymer.Renewal.Counts
#check DirectedPolymer.renewalCountLaplaceTransform_antitone_horizon
```

[Theorem 9.18 · Monotonicity of the renewal count transform in the penalty](../results/DirectedPolymer.renewalCountLaplaceTransform_antitone_penalty.md) · [JSON](../results/DirectedPolymer.renewalCountLaplaceTransform_antitone_penalty.json)

```lean
import DirectedPolymer.Renewal.Counts
#check DirectedPolymer.renewalCountLaplaceTransform_antitone_penalty
```

[Theorem 9.19 · First-gap decomposition of the renewal count transform](../results/DirectedPolymer.renewalCountLaplaceTransform_eq_first_gap.md) · [JSON](../results/DirectedPolymer.renewalCountLaplaceTransform_eq_first_gap.json)

```lean
import DirectedPolymer.Renewal.Counts
#check DirectedPolymer.renewalCountLaplaceTransform_eq_first_gap
```

[Theorem 9.20 · Comparison of renewal count transforms by gap tails](../results/DirectedPolymer.renewalCountLaplaceTransform_le_of_survival_le.md) · [JSON](../results/DirectedPolymer.renewalCountLaplaceTransform_le_of_survival_le.json)

```lean
import DirectedPolymer.Renewal.Counts
#check DirectedPolymer.renewalCountLaplaceTransform_le_of_survival_le
```

## Decay of the renewal count transform

[Theorem 9.21 · Transform bound from a fractional gap moment](../results/DirectedPolymer.renewalCountLaplaceTransform_le_of_finite_gap_moment.md) · [JSON](../results/DirectedPolymer.renewalCountLaplaceTransform_le_of_finite_gap_moment.json)

```lean
import DirectedPolymer.Renewal.Counts
#check DirectedPolymer.renewalCountLaplaceTransform_le_of_finite_gap_moment
```

[Theorem 9.22 · Transform bound from a truncated gap mean](../results/DirectedPolymer.renewalCountLaplaceTransform_le_exp_add_truncated_gap_mean.md) · [JSON](../results/DirectedPolymer.renewalCountLaplaceTransform_le_exp_add_truncated_gap_mean.json)

```lean
import DirectedPolymer.Renewal.Counts
#check DirectedPolymer.renewalCountLaplaceTransform_le_exp_add_truncated_gap_mean
```

[Theorem 9.23 · Transform decay under an inverse-square bound on gap probabilities](../results/DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_quadratic_gap_bound.md) · [JSON](../results/DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_quadratic_gap_bound.json)

```lean
import DirectedPolymer.Renewal.Counts
#check DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_quadratic_gap_bound
```

[Theorem 9.24 · Transform decay under power-law gap asymptotics](../results/DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_gap_asymptotics.md) · [JSON](../results/DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_gap_asymptotics.json)

```lean
import DirectedPolymer.Renewal.Counts
#check DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_gap_asymptotics
```

## Renewal equations and inequalities

[Theorem 9.25 · Renewal mass at the starting time](../results/DirectedPolymer.renewalMassFunction_self.md) · [JSON](../results/DirectedPolymer.renewalMassFunction_self.json)

```lean
import DirectedPolymer.Renewal.Equations
#check DirectedPolymer.renewalMassFunction_self
```

[Theorem 9.26 · Renewal equation at the first gap](../results/DirectedPolymer.renewalMassFunction_eq_sum_first_gap.md) · [JSON](../results/DirectedPolymer.renewalMassFunction_eq_sum_first_gap.json)

```lean
import DirectedPolymer.Renewal.Equations
#check DirectedPolymer.renewalMassFunction_eq_sum_first_gap
```

[Theorem 9.27 · Renewal equation at the last gap](../results/DirectedPolymer.renewalMassFunction_eq_sum_last_gap.md) · [JSON](../results/DirectedPolymer.renewalMassFunction_eq_sum_last_gap.json)

```lean
import DirectedPolymer.Renewal.Equations
#check DirectedPolymer.renewalMassFunction_eq_sum_last_gap
```

[Theorem 9.28 · Comparison of renewal masses](../results/DirectedPolymer.renewalMassFunction_mono.md) · [JSON](../results/DirectedPolymer.renewalMassFunction_mono.json)

```lean
import DirectedPolymer.Renewal.Equations
#check DirectedPolymer.renewalMassFunction_mono
```

[Theorem 9.29 · Comparing two renewal inequalities](../results/DirectedPolymer.le_of_renewal_convolution_inequalities.md) · [JSON](../results/DirectedPolymer.le_of_renewal_convolution_inequalities.json)

```lean
import DirectedPolymer.Renewal.Equations
#check DirectedPolymer.le_of_renewal_convolution_inequalities
```

[Theorem 9.30 · Bound on partial sums of a renewal inequality](../results/DirectedPolymer.sum_range_le_of_renewal_convolution_inequality.md) · [JSON](../results/DirectedPolymer.sum_range_le_of_renewal_convolution_inequality.json)

```lean
import DirectedPolymer.Renewal.Equations
#check DirectedPolymer.sum_range_le_of_renewal_convolution_inequality
```

[Theorem 9.31 · Summability from a renewal inequality](../results/DirectedPolymer.summable_and_tsum_le_of_renewal_convolution_inequality.md) · [JSON](../results/DirectedPolymer.summable_and_tsum_le_of_renewal_convolution_inequality.json)

```lean
import DirectedPolymer.Renewal.Equations
#check DirectedPolymer.summable_and_tsum_le_of_renewal_convolution_inequality
```

## Related results from other topics

Each entry keeps its original number. Follow a title to read the assumptions and the full statement.

### Renewal decompositions and collision counts

- [Theorem 1.43 · First return decomposition](../results/DirectedPolymer.referenceWalk_first_return_renewal.md) · Paths and partition functions
- [Theorem 4.20 · Tail of a defective renewal measure](../results/DirectedPolymer.tendsto_renewalMassFunction_tail_div_gap_tail.md) · Second moments and convergence
- [Theorem 13.13 · Renewal representation of the second moment](../results/DirectedPolymer.normalizedPointToPlane_second_moments_eq_renewal_sums.md) · Spatial covariance and meetings of two paths
- [Theorem 18.3 · Second moment at a fixed degree of the polymer expansion](../results/DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md) · Polynomial chaos and the polymer expansion

### Convolution inequalities and recursions

- [Theorem 7.10 · Uniform bound for a convolution inequality](../results/DirectedPolymer.le_div_one_sub_tsum_of_renewal_convolution_inequality.md) · Changes of measure and coarse graining
- [Theorem 7.11 · Uniform bound for a delayed recursion](../results/DirectedPolymer.le_div_one_sub_of_finite_block_recursion.md) · Changes of measure and coarse graining
