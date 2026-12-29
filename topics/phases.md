# Martingales and disorder phases

Relate the normalized partition function to its limit, uniform integrability and the disorder phase.

[Compare with the literature](../comparisons.html#topic-3) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Read in a browser](phases.html)

## The phase threshold

[Definition 3.4 · Critical inverse temperature for weak disorder](../results/DirectedPolymer.criticalInverseTemperature.md) · [JSON](../results/DirectedPolymer.criticalInverseTemperature.json)

```lean
import DirectedPolymer.CriticalInverseTemperature
#check DirectedPolymer.criticalInverseTemperature
```

[Theorem 3.5 · Monotonicity of truncated means in inverse temperature](../results/DirectedPolymer.lintegral_min_normalizedPointToPlanePartitionFunction_le_of_inverseTemperature_le.md) · [JSON](../results/DirectedPolymer.lintegral_min_normalizedPointToPlanePartitionFunction_le_of_inverseTemperature_le.json)

```lean
import DirectedPolymer.CriticalInverseTemperature
#check DirectedPolymer.lintegral_min_normalizedPointToPlanePartitionFunction_le_of_inverseTemperature_le
```

[Theorem 3.6 · Truncated mean criterion for strong disorder](../results/DirectedPolymer.strongDisorder_iff_tendsto_lintegral_min_one_zero.md) · [JSON](../results/DirectedPolymer.strongDisorder_iff_tendsto_lintegral_min_one_zero.json)

```lean
import DirectedPolymer.CriticalInverseTemperature
#check DirectedPolymer.strongDisorder_iff_tendsto_lintegral_min_one_zero
```

[Theorem 3.7 · Reduction of both disorder phases to the origin in the product environment](../results/DirectedPolymer.disorderPhases_iff_canonical.md) · [JSON](../results/DirectedPolymer.disorderPhases_iff_canonical.json)

```lean
import DirectedPolymer.CriticalInverseTemperature
#check DirectedPolymer.disorderPhases_iff_canonical
```

[Theorem 3.8 · Weak disorder at zero inverse temperature](../results/DirectedPolymer.weakDisorder_zero.md) · [JSON](../results/DirectedPolymer.weakDisorder_zero.json)

```lean
import DirectedPolymer.CriticalInverseTemperature
#check DirectedPolymer.weakDisorder_zero
```

[Theorem 3.9 · Weak disorder at lower inverse temperatures](../results/DirectedPolymer.weakDisorder_of_inverseTemperature_le.md) · [JSON](../results/DirectedPolymer.weakDisorder_of_inverseTemperature_le.json)

```lean
import DirectedPolymer.CriticalInverseTemperature
#check DirectedPolymer.weakDisorder_of_inverseTemperature_le
```

[Theorem 3.10 · Strong disorder at higher inverse temperatures](../results/DirectedPolymer.strongDisorder_of_inverseTemperature_le.md) · [JSON](../results/DirectedPolymer.strongDisorder_of_inverseTemperature_le.json)

```lean
import DirectedPolymer.CriticalInverseTemperature
#check DirectedPolymer.strongDisorder_of_inverseTemperature_le
```

[Theorem 3.3 · Weak disorder below the critical point](../results/DirectedPolymer.weakDisorder_of_lt_criticalInverseTemperature.md) · [JSON](../results/DirectedPolymer.weakDisorder_of_lt_criticalInverseTemperature.json)

```lean
import DirectedPolymer.CriticalInverseTemperature
#check DirectedPolymer.weakDisorder_of_lt_criticalInverseTemperature
```

[Theorem 3.11 · Strong disorder above the critical point](../results/DirectedPolymer.strongDisorder_of_criticalInverseTemperature_lt.md) · [JSON](../results/DirectedPolymer.strongDisorder_of_criticalInverseTemperature_lt.json)

```lean
import DirectedPolymer.CriticalInverseTemperature
#check DirectedPolymer.strongDisorder_of_criticalInverseTemperature_lt
```

## Translations of the field

[Definition 3.12 · Space and time shifts of the environment](../results/DirectedPolymer.environmentShift.md) · [JSON](../results/DirectedPolymer.environmentShift.json)

```lean
import DirectedPolymer.DisorderPhases
#check DirectedPolymer.environmentShift
```

[Definition 3.1 · Weak disorder](../results/DirectedPolymer.WeakDisorder.md) · [JSON](../results/DirectedPolymer.WeakDisorder.json)

```lean
import DirectedPolymer.DisorderPhases
#check DirectedPolymer.WeakDisorder
```

[Definition 3.13 · Strong disorder](../results/DirectedPolymer.StrongDisorder.md) · [JSON](../results/DirectedPolymer.StrongDisorder.json)

```lean
import DirectedPolymer.DisorderPhases
#check DirectedPolymer.StrongDisorder
```

[Theorem 3.14 · Composition of environment shifts](../results/DirectedPolymer.environmentShift_zero_and_comp.md) · [JSON](../results/DirectedPolymer.environmentShift_zero_and_comp.json)

```lean
import DirectedPolymer.DisorderPhases
#check DirectedPolymer.environmentShift_zero_and_comp
```

[Theorem 3.15 · Translation of partition functions](../results/DirectedPolymer.partitionFunctions_environmentShift.md) · [JSON](../results/DirectedPolymer.partitionFunctions_environmentShift.json)

```lean
import DirectedPolymer.DisorderPhases
#check DirectedPolymer.partitionFunctions_environmentShift
```

[Theorem 3.16 · Translation of normalized partition functions](../results/DirectedPolymer.normalizedPartitionFunctions_environmentShift.md) · [JSON](../results/DirectedPolymer.normalizedPartitionFunctions_environmentShift.json)

```lean
import DirectedPolymer.DisorderPhases
#check DirectedPolymer.normalizedPartitionFunctions_environmentShift
```

[Theorem 3.17 · Shift invariance of the disorder law](../results/DirectedPolymer.environmentShift_preserves_iid_law.md) · [JSON](../results/DirectedPolymer.environmentShift_preserves_iid_law.json)

```lean
import DirectedPolymer.DisorderPhases
#check DirectedPolymer.environmentShift_preserves_iid_law
```

## Identifying the phase

[Theorem 3.18 · Disorder phases from the lower limit of the normalized partition function](../results/DirectedPolymer.disorderPhases_iff_lowerLimit.md) · [JSON](../results/DirectedPolymer.disorderPhases_iff_lowerLimit.json)

```lean
import DirectedPolymer.DisorderPhases
#check DirectedPolymer.disorderPhases_iff_lowerLimit
```

[Theorem 3.19 · Zero-one law for weak disorder](../results/DirectedPolymer.disorder_zero_one_law.md) · [JSON](../results/DirectedPolymer.disorder_zero_one_law.json)

```lean
import DirectedPolymer.DisorderPhases
#check DirectedPolymer.disorder_zero_one_law
```

[Theorem 3.2 · Uniform integrability criterion for weak disorder](../results/DirectedPolymer.disorderPhases_iff_uniformIntegrable.md) · [JSON](../results/DirectedPolymer.disorderPhases_iff_uniformIntegrable.json)

```lean
import DirectedPolymer.DisorderPhases
#check DirectedPolymer.disorderPhases_iff_uniformIntegrable
```

[Theorem 3.20 · Invariance of the phase under shifts](../results/DirectedPolymer.disorderPhases_environmentShift.md) · [JSON](../results/DirectedPolymer.disorderPhases_environmentShift.json)

```lean
import DirectedPolymer.DisorderPhases
#check DirectedPolymer.disorderPhases_environmentShift
```

## The martingale limit

[Definition 3.21 · Lower limit of the normalized partition functions](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit.json)

```lean
import DirectedPolymer.MartingaleLimits
#check DirectedPolymer.normalizedPointToPlanePartitionFunctionLowerLimit
```

[Theorem 3.22 · Almost sure convergence of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit.json)

```lean
import DirectedPolymer.MartingaleLimits
#check DirectedPolymer.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit
```

[Theorem 3.23 · Uniform integrability and preservation of the mean](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_uniformIntegrable_iff.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_uniformIntegrable_iff.json)

```lean
import DirectedPolymer.MartingaleLimits
#check DirectedPolymer.normalizedPointToPlanePartitionFunction_uniformIntegrable_iff
```

[Theorem 3.24 · Convergence of fractional moments of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_fractional_moments_tendsto.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_fractional_moments_tendsto.json)

```lean
import DirectedPolymer.MartingaleLimits
#check DirectedPolymer.normalizedPointToPlanePartitionFunction_fractional_moments_tendsto
```

[Theorem 3.25 · Maximal and fractional moments in strong disorder](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_strong_disorder_consequences.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_strong_disorder_consequences.json)

```lean
import DirectedPolymer.MartingaleLimits
#check DirectedPolymer.normalizedPointToPlanePartitionFunction_strong_disorder_consequences
```

## Related results from other topics

Each entry keeps its original number. Follow a title to read the assumptions and the full statement.

### The partition function as a martingale

- [Definition 1.57 · Disorder filtration](../results/DirectedPolymer.disorderFiltration.md) · Paths and partition functions
- [Theorem 1.62 · Martingale property of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunction_martingale_property.md) · Paths and partition functions
- [Theorem 1.63 · Real-valued martingale version of the normalized partition function](../results/DirectedPolymer.exists_real_martingale_version_normalizedPointToPlanePartitionFunction.md) · Paths and partition functions
- [Theorem 12.7 · The first crossing is a stopping time](../results/DirectedPolymer.isStoppingTime_firstCrossingTime_normalizedPointToPlane.md) · Crossings and moments in weak disorder

### Criteria for weak and strong disorder

- [Theorem 4.13 · Weak disorder under the second-moment condition](../results/DirectedPolymer.normalizedPointToPlane_second_moment_bound_and_weakDisorder.md) · Second moments and convergence
- [Theorem 6.5 · Strong disorder and almost sure divergence of the endpoint overlap series](../results/DirectedPolymer.strongDisorder_iff_not_summable_endpointOverlap.md) · Visits and overlap
- [Theorem 10.1 · Recurrent collisions imply strong disorder for nonconstant disorder and admissible β ≠ 0](../results/DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top.md) · Collision and entropy criteria
- [Theorem 10.2 · Entropy criterion for strong disorder](../results/DirectedPolymer.strongDisorder_of_incrementEntropy_lt_klDiv.md) · Collision and entropy criteria
- [Theorem 11.16 · Weak disorder and integrability of the all-time supremum of Wₙ](../results/DirectedPolymer.weakDisorder_iff_lintegral_iSup_lt_top.md) · Convex order and disorder phases
- [Theorem 12.1 · Weak disorder criterion via a uniform moment bound of order 1 < p < 2](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md) · Crossings and moments in weak disorder
- [Theorem 12.2 · Weak disorder criterion via a uniform negative moment bound](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.md) · Crossings and moments in weak disorder
- [Theorem 12.10 · Disorder phases from the mean at the first crossing](../results/DirectedPolymer.disorderPhases_iff_first_crossing_mean.md) · Crossings and moments in weak disorder

### Disorder phases and free energy

- [Theorem 5.2 · Zero normalized free energy up to the critical point](../results/DirectedPolymer.normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature.md) · Free energy and critical points
- [Theorem 7.3 · Negative normalized free energy implies strong disorder](../results/DirectedPolymer.strongDisorder_of_normalizedFreeEnergy_neg.md) · Changes of measure and coarse graining
- [Theorem 7.44 · Weak disorder implies zero normalized free energy](../results/DirectedPolymer.normalizedFreeEnergy_eq_zero_of_weakDisorder.md) · Changes of measure and coarse graining
- [Theorem 19.3 · Strong and very strong disorder for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_strongDisorder_iff_normalizedFreeEnergy_neg.md) · Changes of measure and negative free energy

### Disorder at the two critical points

- [Theorem 10.3 · Weak disorder up to the second-moment boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.md) · Collision and entropy criteria
- [Theorem 19.31 · Weak disorder at criticality above the second-moment threshold](../results/DirectedPolymer.weakDisorder_at_criticalInverseTemperature_of_l2CriticalInverseTemperature_lt.md) · Changes of measure and negative free energy
- [Theorem 19.32 · Weak disorder at the critical inverse temperature for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_at_criticalInverseTemperature.md) · Changes of measure and negative free energy
