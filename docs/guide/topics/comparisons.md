# Convex order and disorder phases

Compare two laws using expectations of convex functions. Follow a change of inverse temperature, site weights or increments through to the phase and the free energy.

[Compare with the literature](../comparisons.html#topic-11) · [All topics](../INDEX.md) · [Agent guide](../AGENT-GUIDE.md) · [Read in a browser](comparisons.html)

## Convex order of random variables

[Definition 11.4 · Convex order of probability measures](../results/DirectedPolymer.ConvexOrder.md) · [JSON](../results/DirectedPolymer.ConvexOrder.json)

```lean
import DirectedPolymer.Frozen.PolymerComparisons.A3
#check DirectedPolymer.ConvexOrder
```

[Theorem 11.1 · Convex order by excess above a threshold](../results/DirectedPolymer.convexOrder_iff_integral_posPart_le.md) · [JSON](../results/DirectedPolymer.convexOrder_iff_integral_posPart_le.json)

```lean
import DirectedPolymer.Frozen.PolymerComparisons.A1
#check DirectedPolymer.convexOrder_iff_integral_posPart_le
```

[Theorem 11.5 · Convex order by truncated means](../results/DirectedPolymer.convexOrder_iff_integral_min_ge_of_nonneg.md) · [JSON](../results/DirectedPolymer.convexOrder_iff_integral_min_ge_of_nonneg.json)

```lean
import DirectedPolymer.Frozen.PolymerComparisons.A2
#check DirectedPolymer.convexOrder_iff_integral_min_ge_of_nonneg
```

[Theorem 11.6 · Conditional expectation decreases variability in convex order](../results/DirectedPolymer.convexOrder_condExp.md) · [JSON](../results/DirectedPolymer.convexOrder_condExp.json)

```lean
import DirectedPolymer.Frozen.PolymerComparisons.A3
#check DirectedPolymer.convexOrder_condExp
```

[Theorem 11.7 · Convex order for functions convex on the positive half-line](../results/DirectedPolymer.ConvexOrder.integral_le_of_convexOn_Ioi.md) · [JSON](../results/DirectedPolymer.ConvexOrder.integral_le_of_convexOn_Ioi.json)

```lean
import DirectedPolymer.Frozen.PolymerComparisons.A4
#check DirectedPolymer.ConvexOrder.integral_le_of_convexOn_Ioi
```

[Theorem 11.8 · Convex order and moments of order at least one](../results/DirectedPolymer.ConvexOrder.lintegral_rpow_le_of_nonneg.md) · [JSON](../results/DirectedPolymer.ConvexOrder.lintegral_rpow_le_of_nonneg.json)

```lean
import DirectedPolymer.Frozen.PolymerComparisons.A5
#check DirectedPolymer.ConvexOrder.lintegral_rpow_le_of_nonneg
```

[Theorem 11.9 · Fractional moments under convex order](../results/DirectedPolymer.ConvexOrder.lintegral_rpow_ge_of_nonneg.md) · [JSON](../results/DirectedPolymer.ConvexOrder.lintegral_rpow_ge_of_nonneg.json)

```lean
import DirectedPolymer.Frozen.PolymerComparisons.A6
#check DirectedPolymer.ConvexOrder.lintegral_rpow_ge_of_nonneg
```

## Polymer laws at finite times

[Definition 11.10 · Law of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw.json)

```lean
import DirectedPolymer.Frozen.PolymerComparisons.A3
#check DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw
```

[Theorem 11.11 · Independence of the partition function law from the starting point](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw_eq_map_and_mean.md) · [JSON](../results/DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw_eq_map_and_mean.json)

```lean
import DirectedPolymer.Frozen.PolymerComparisons.B1
#check DirectedPolymer.normalizedPointToPlanePartitionFunctionLaw_eq_map_and_mean
```

[Theorem 11.2 · Convex order of normalized partition functions as inverse temperature varies](../results/DirectedPolymer.convexOrder_of_inverseTemperature_le.md) · [JSON](../results/DirectedPolymer.convexOrder_of_inverseTemperature_le.json)

```lean
import DirectedPolymer.Frozen.PolymerComparisons.B2
#check DirectedPolymer.convexOrder_of_inverseTemperature_le
```

[Theorem 11.12 · Convex order from normalized site weights to normalized partition functions](../results/DirectedPolymer.convexOrder_of_normalizedDisorderWeight.md) · [JSON](../results/DirectedPolymer.convexOrder_of_normalizedDisorderWeight.json)

```lean
import DirectedPolymer.Frozen.PolymerComparisons.B3
#check DirectedPolymer.convexOrder_of_normalizedDisorderWeight
```

[Theorem 11.13 · Convex order of normalized partition functions under convolution of step laws](../results/DirectedPolymer.convexOrder_of_convolution.md) · [JSON](../results/DirectedPolymer.convexOrder_of_convolution.json)

```lean
import DirectedPolymer.Frozen.PolymerComparisons.B4
#check DirectedPolymer.convexOrder_of_convolution
```

[Theorem 11.14 · Conditional expectation of a convex function of the partition function ratio](../results/DirectedPolymer.condExp_convex_ratio_le.md) · [JSON](../results/DirectedPolymer.condExp_convex_ratio_le.json)

```lean
import DirectedPolymer.Frozen.NegativeMoments.A3
#check DirectedPolymer.condExp_convex_ratio_le
```

## Consequences at large times

[Theorem 11.3 · Transfer of disorder phases by convex order](../results/DirectedPolymer.disorderPhases_of_convexOrder.md) · [JSON](../results/DirectedPolymer.disorderPhases_of_convexOrder.json)

```lean
import DirectedPolymer.Frozen.PolymerComparisons.B5
#check DirectedPolymer.disorderPhases_of_convexOrder
```

[Theorem 11.15 · Comparison of normalized free energies by convex order](../results/DirectedPolymer.normalizedFreeEnergy_le_of_convexOrder.md) · [JSON](../results/DirectedPolymer.normalizedFreeEnergy_le_of_convexOrder.json)

```lean
import DirectedPolymer.Frozen.PolymerComparisons.B6
#check DirectedPolymer.normalizedFreeEnergy_le_of_convexOrder
```

[Theorem 11.16 · Weak disorder and integrability of the all-time supremum of Wₙ](../results/DirectedPolymer.weakDisorder_iff_lintegral_iSup_lt_top.md) · [JSON](../results/DirectedPolymer.weakDisorder_iff_lintegral_iSup_lt_top.json)

```lean
import DirectedPolymer.Frozen.StoppedMoments.C3
#check DirectedPolymer.weakDisorder_iff_lintegral_iSup_lt_top
```

[Definition 11.17 · Integrability exponent of the normalized partition function](../results/DirectedPolymer.partitionFunctionIntegrabilityExponent.md) · [JSON](../results/DirectedPolymer.partitionFunctionIntegrabilityExponent.json)

```lean
import DirectedPolymer.Frozen.PolymerComparisons.A3
#check DirectedPolymer.partitionFunctionIntegrabilityExponent
```

[Theorem 11.18 · Comparison of integrability exponents by convex order](../results/DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_convexOrder.md) · [JSON](../results/DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_convexOrder.json)

```lean
import DirectedPolymer.Frozen.PolymerComparisons.C6
#check DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_convexOrder
```

[Theorem 11.19 · Integrability exponent as a function of inverse temperature](../results/DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_inverseTemperature_le.md) · [JSON](../results/DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_inverseTemperature_le.json)

```lean
import DirectedPolymer.Frozen.PolymerComparisons.C7
#check DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_inverseTemperature_le
```

## Related results from other topics

Each entry keeps its original number. Follow a title to read the assumptions and the full statement.

### Monotonicity and comparison of disorder phases

- [Theorem 3.5 · Monotonicity of truncated means in inverse temperature](../results/DirectedPolymer.lintegral_min_normalizedPointToPlanePartitionFunction_le_of_inverseTemperature_le.md) · Martingales and disorder phases
- [Theorem 3.9 · Weak disorder at lower inverse temperatures](../results/DirectedPolymer.weakDisorder_of_inverseTemperature_le.md) · Martingales and disorder phases
- [Theorem 3.10 · Strong disorder at higher inverse temperatures](../results/DirectedPolymer.strongDisorder_of_inverseTemperature_le.md) · Martingales and disorder phases

### Moments and uniform integrability

- [Theorem 3.2 · Uniform integrability criterion for weak disorder](../results/DirectedPolymer.disorderPhases_iff_uniformIntegrable.md) · Martingales and disorder phases
- [Theorem 10.12 · Weak disorder from a uniform moment bound of order greater than one](../results/DirectedPolymer.weakDisorder_of_uniform_rpow_moment_bound.md) · Collision and entropy criteria
- [Theorem 12.1 · Weak disorder criterion via a uniform moment bound of order 1 < p < 2](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_moment_bound.md) · Crossings and moments in weak disorder
- [Theorem 12.2 · Weak disorder criterion via a uniform negative moment bound](../results/DirectedPolymer.weakDisorder_iff_exists_uniform_negative_moment_bound.md) · Crossings and moments in weak disorder

### Further reading

- [Theorem 10.3 · Weak disorder up to the second-moment boundary for simple symmetric walk](../results/DirectedPolymer.simpleSymmetric_weakDisorder_of_variance_mul_green_le_one.md) · Collision and entropy criteria
