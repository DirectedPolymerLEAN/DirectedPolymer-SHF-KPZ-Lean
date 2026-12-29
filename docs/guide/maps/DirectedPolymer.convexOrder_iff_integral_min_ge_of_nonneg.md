# Theorem 11.5 · Convex order by truncated means — dependency map

[Interactive map](DirectedPolymer.convexOrder_iff_integral_min_ge_of_nonneg.html) · [Dependency data](DirectedPolymer.convexOrder_iff_integral_min_ge_of_nonneg.json) · [Theorem 11.5 · Convex order by truncated means](../results/DirectedPolymer.convexOrder_iff_integral_min_ge_of_nonneg.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.PolymerComparisons.A2
#check DirectedPolymer.convexOrder_iff_integral_min_ge_of_nonneg
```

One import loads the prerequisites. The laws being compared have finite first moments. Use the additional support and integrability conditions on the function in the statement.

For nonnegative integrable variables, convex order is equivalent to equality of means and the reverse comparison of expected values after truncation at every nonnegative level.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Convex order by truncated means” uses “Convex order of probability measures”.

“Convex order by truncated means” shares an internal proof step with “Convex order by excess above a threshold”. The public counterpart is outside the dependency count.

## All indexed dependencies (1)

### Named in the type

- [Definition 11.4 · Convex order of probability measures](../results/DirectedPolymer.ConvexOrder.md) · definition · `DirectedPolymer.ConvexOrder` · [map](DirectedPolymer.ConvexOrder.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 11.1 · Convex order by excess above a threshold](../results/DirectedPolymer.convexOrder_iff_integral_posPart_le.md) · theorem · `DirectedPolymer.convexOrder_iff_integral_posPart_le` · [map](DirectedPolymer.convexOrder_iff_integral_posPart_le.md)
- [Theorem 11.13 · Convex order of normalized partition functions under convolution of step laws](../results/DirectedPolymer.convexOrder_of_convolution.md) · theorem · `DirectedPolymer.convexOrder_of_convolution` · [map](DirectedPolymer.convexOrder_of_convolution.md)
- [Theorem 11.2 · Convex order of normalized partition functions as inverse temperature varies](../results/DirectedPolymer.convexOrder_of_inverseTemperature_le.md) · theorem · `DirectedPolymer.convexOrder_of_inverseTemperature_le` · [map](DirectedPolymer.convexOrder_of_inverseTemperature_le.md)
- [Theorem 11.12 · Convex order from normalized site weights to normalized partition functions](../results/DirectedPolymer.convexOrder_of_normalizedDisorderWeight.md) · theorem · `DirectedPolymer.convexOrder_of_normalizedDisorderWeight` · [map](DirectedPolymer.convexOrder_of_normalizedDisorderWeight.md)
- [Theorem 11.3 · Transfer of disorder phases by convex order](../results/DirectedPolymer.disorderPhases_of_convexOrder.md) · theorem · `DirectedPolymer.disorderPhases_of_convexOrder` · [map](DirectedPolymer.disorderPhases_of_convexOrder.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
