# Theorem 5.8 · Moments of the product density for exponential tilting — dependency map

[Interactive map](DirectedPolymer.integrable_finiteEnvironmentTiltDensity_rpow_and_integral_eq.html) · [Dependency data](DirectedPolymer.integrable_finiteEnvironmentTiltDensity_rpow_and_integral_eq.json) · [Theorem 5.8 · Moments of the product density for exponential tilting](../results/DirectedPolymer.integrable_finiteEnvironmentTiltDensity_rpow_and_integral_eq.md)

## Using the theorem

```lean
import DirectedPolymer.EnvironmentTilts
#check DirectedPolymer.integrable_finiteEnvironmentTiltDensity_rpow_and_integral_eq
```

One import loads the prerequisites. Tilt finitely many coordinates. For the joint-law calculations use independent variables with their prescribed marginal laws. The density is taken with respect to the original probability law.

Write D for the product density for independent coordinates and λⱼ(t) for the logarithm of the exponential moment at t of coordinate j. For any real q, assume these moments are finite at tⱼ and qtⱼ for each selected j. Then D^q is integrable and log E[D^q] is the sum of λⱼ(qtⱼ) − qλⱼ(tⱼ) over the selected coordinates.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Moments of the product density” uses “Density for a finite exponential tilt”.

## All indexed dependencies (1)

### Named in the type

- [Definition 5.4 · Density for a finite exponential tilt](../results/DirectedPolymer.finiteEnvironmentTiltDensity.md) · definition · `DirectedPolymer.finiteEnvironmentTiltDensity` · [map](DirectedPolymer.finiteEnvironmentTiltDensity.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
