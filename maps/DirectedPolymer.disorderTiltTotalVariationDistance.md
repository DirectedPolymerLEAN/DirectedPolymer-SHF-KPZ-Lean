# Definition 10.4 · Total variation under the one-site tilt — dependency map

[Interactive map](DirectedPolymer.disorderTiltTotalVariationDistance.html) · [Dependency data](DirectedPolymer.disorderTiltTotalVariationDistance.json) · [Definition 10.4 · Total variation under the one-site tilt](../results/DirectedPolymer.disorderTiltTotalVariationDistance.md)

## Using the definition

```lean
import DirectedPolymer.AlmostSureInvariance
#check DirectedPolymer.disorderTiltTotalVariationDistance
```

One import loads the prerequisites. Use the one-site probability law at an admissible β.

The total variation distance Δ between the law of ω and its tilt by Y is defined as the expectation of max(Y − 1, 0).

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Total variation under the one-site tilt” uses “A normalized site weight”.

## All indexed dependencies (1)

### Additional ingredients in the construction

- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)

## Used by (3)

### Collision and entropy criteria

- [Theorem 10.7 · Collision criterion for vanishing critical inverse temperatures](../results/DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top.md) · theorem · `DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top` · [map](DirectedPolymer.criticalInverseTemperatures_eq_zero_iff_collisionGreenFunction_eq_top.md)
- [Theorem 10.1 · Recurrent collisions imply strong disorder for nonconstant disorder and admissible β ≠ 0](../results/DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top.md) · theorem · `DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top` · [map](DirectedPolymer.strongDisorder_of_collisionGreenFunction_eq_top.md)
- [Theorem 10.6 · Simultaneous vanishing of the two critical inverse temperatures](../results/DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero.md) · theorem · `DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero` · [map](DirectedPolymer.criticalInverseTemperature_eq_zero_iff_l2CriticalInverseTemperature_eq_zero.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
