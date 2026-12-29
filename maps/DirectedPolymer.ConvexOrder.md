# Definition 11.4 · Convex order of probability measures — dependency map

[Interactive map](DirectedPolymer.ConvexOrder.html) · [Dependency data](DirectedPolymer.ConvexOrder.json) · [Definition 11.4 · Convex order of probability measures](../results/DirectedPolymer.ConvexOrder.md)

## Using the definition

```lean
import DirectedPolymer.Frozen.PolymerComparisons.A3
#check DirectedPolymer.ConvexOrder
```

One import loads the prerequisites. Both measures must be probability laws with finite first moments. These requirements are included in the definition.

Two integrable probability laws are ordered in convex order if every convex real function integrable under both has smaller or equal expectation under the first law.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Convex order by truncated means” uses “Convex order of probability measures”.

“Increasing inverse temperature increases convex order” uses “Convex order of probability measures”.

“Transfer of weak and strong disorder by convex order” uses “Convex order of probability measures”.

## All indexed dependencies (0)

No earlier indexed library dependency.

## Used by (13)

### Convex order and disorder phases

- [Theorem 11.15 · Comparison of normalized free energies by convex order](../results/DirectedPolymer.normalizedFreeEnergy_le_of_convexOrder.md) · theorem · `DirectedPolymer.normalizedFreeEnergy_le_of_convexOrder` · [map](DirectedPolymer.normalizedFreeEnergy_le_of_convexOrder.md)
- [Theorem 11.12 · Convex order from normalized site weights to normalized partition functions](../results/DirectedPolymer.convexOrder_of_normalizedDisorderWeight.md) · theorem · `DirectedPolymer.convexOrder_of_normalizedDisorderWeight` · [map](DirectedPolymer.convexOrder_of_normalizedDisorderWeight.md)
- [Theorem 11.18 · Comparison of integrability exponents by convex order](../results/DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_convexOrder.md) · theorem · `DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_convexOrder` · [map](DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_convexOrder.md)
- [Theorem 11.8 · Convex order and moments of order at least one](../results/DirectedPolymer.ConvexOrder.lintegral_rpow_le_of_nonneg.md) · theorem · `DirectedPolymer.ConvexOrder.lintegral_rpow_le_of_nonneg` · [map](DirectedPolymer.ConvexOrder.lintegral_rpow_le_of_nonneg.md)
- [Theorem 11.6 · Conditional expectation decreases variability in convex order](../results/DirectedPolymer.convexOrder_condExp.md) · theorem · `DirectedPolymer.convexOrder_condExp` · [map](DirectedPolymer.convexOrder_condExp.md)
- [Theorem 11.1 · Convex order by excess above a threshold](../results/DirectedPolymer.convexOrder_iff_integral_posPart_le.md) · theorem · `DirectedPolymer.convexOrder_iff_integral_posPart_le` · [map](DirectedPolymer.convexOrder_iff_integral_posPart_le.md)
- [Theorem 11.5 · Convex order by truncated means](../results/DirectedPolymer.convexOrder_iff_integral_min_ge_of_nonneg.md) · theorem · `DirectedPolymer.convexOrder_iff_integral_min_ge_of_nonneg` · [map](DirectedPolymer.convexOrder_iff_integral_min_ge_of_nonneg.md)
- [Theorem 11.7 · Convex order for functions convex on the positive half-line](../results/DirectedPolymer.ConvexOrder.integral_le_of_convexOn_Ioi.md) · theorem · `DirectedPolymer.ConvexOrder.integral_le_of_convexOn_Ioi` · [map](DirectedPolymer.ConvexOrder.integral_le_of_convexOn_Ioi.md)
- [Theorem 11.13 · Convex order of normalized partition functions under convolution of step laws](../results/DirectedPolymer.convexOrder_of_convolution.md) · theorem · `DirectedPolymer.convexOrder_of_convolution` · [map](DirectedPolymer.convexOrder_of_convolution.md)
- [Theorem 11.19 · Integrability exponent as a function of inverse temperature](../results/DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_inverseTemperature_le.md) · theorem · `DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_inverseTemperature_le` · [map](DirectedPolymer.partitionFunctionIntegrabilityExponent_le_of_inverseTemperature_le.md)
- [Theorem 11.2 · Convex order of normalized partition functions as inverse temperature varies](../results/DirectedPolymer.convexOrder_of_inverseTemperature_le.md) · theorem · `DirectedPolymer.convexOrder_of_inverseTemperature_le` · [map](DirectedPolymer.convexOrder_of_inverseTemperature_le.md)
- [Theorem 11.9 · Fractional moments under convex order](../results/DirectedPolymer.ConvexOrder.lintegral_rpow_ge_of_nonneg.md) · theorem · `DirectedPolymer.ConvexOrder.lintegral_rpow_ge_of_nonneg` · [map](DirectedPolymer.ConvexOrder.lintegral_rpow_ge_of_nonneg.md)
- [Theorem 11.3 · Transfer of disorder phases by convex order](../results/DirectedPolymer.disorderPhases_of_convexOrder.md) · theorem · `DirectedPolymer.disorderPhases_of_convexOrder` · [map](DirectedPolymer.disorderPhases_of_convexOrder.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
