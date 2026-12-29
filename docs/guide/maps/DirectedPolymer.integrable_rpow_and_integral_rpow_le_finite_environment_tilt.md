# Theorem 5.10 · Bounding a fractional moment under the original law by a change of measure — dependency map

[Interactive map](DirectedPolymer.integrable_rpow_and_integral_rpow_le_finite_environment_tilt.html) · [Dependency data](DirectedPolymer.integrable_rpow_and_integral_rpow_le_finite_environment_tilt.json) · [Theorem 5.10 · Bounding a fractional moment under the original law by a change of measure](../results/DirectedPolymer.integrable_rpow_and_integral_rpow_le_finite_environment_tilt.md)

## Using the theorem

```lean
import DirectedPolymer.EnvironmentTilts
#check DirectedPolymer.integrable_rpow_and_integral_rpow_le_finite_environment_tilt
```

One import loads the prerequisites. Tilt finitely many coordinates. For the joint-law calculations use independent variables with their prescribed marginal laws. The density is taken with respect to the original probability law.

Let D be the product density and fix 0 < γ < 1. For every selected tilt t assume the exponential moments at t and at −γt/(1−γ) are finite. Suppose X is nonnegative almost surely and has finite mean under the tilted law. Write A for this mean. Under the original law, X^(γ) is integrable and its expectation is at most A^(γ) (E[D^(−γ/(1−γ))])^(1−γ).

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Bounding a fractional moment under the original law by a change of measure” uses “Hölder’s inequality with a change of measure”.

“Bounding a fractional moment under the original law by a change of measure” uses “Density for a finite exponential tilt”.

## All indexed dependencies (2)

### Additional ingredients in the proof

- [Definition 5.4 · Density for a finite exponential tilt](../results/DirectedPolymer.finiteEnvironmentTiltDensity.md) · definition · `DirectedPolymer.finiteEnvironmentTiltDensity` · [map](DirectedPolymer.finiteEnvironmentTiltDensity.md)
- [Theorem 7.8 · Hölder’s inequality with a change of measure](../results/DirectedPolymer.integrable_rpow_and_integral_rpow_le_change_of_measure.md) · theorem · `DirectedPolymer.integrable_rpow_and_integral_rpow_le_change_of_measure` · [map](DirectedPolymer.integrable_rpow_and_integral_rpow_le_change_of_measure.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
