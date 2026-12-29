# Theorem 5.9 · Exponential bound on the cost of small tilts — dependency map

[Interactive map](DirectedPolymer.exists_uniform_finite_environment_tilt_cost_bound.html) · [Dependency data](DirectedPolymer.exists_uniform_finite_environment_tilt_cost_bound.json) · [Theorem 5.9 · Exponential bound on the cost of small tilts](../results/DirectedPolymer.exists_uniform_finite_environment_tilt_cost_bound.md)

## Using the theorem

```lean
import DirectedPolymer.EnvironmentTilts
#check DirectedPolymer.exists_uniform_finite_environment_tilt_cost_bound
```

One import loads the prerequisites. Tilt finitely many coordinates. For the joint-law calculations use independent variables with their prescribed marginal laws. The density is taken with respect to the original probability law.

Fix 0 < γ < 1 and a common disorder law with a finite exponential moment of the absolute value at some positive parameter. For independent coordinates let D be the product density. There are positive constants r and C depending only on the law and γ. If every selected tilt has absolute value at most r, then (E[D^(−γ/(1−γ))])^(1−γ) is at most the exponential of C times the sum of the squared tilts. This holds for every finite selection.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Exponential bound on the cost of small tilts” uses “Density for a finite exponential tilt”.

## All indexed dependencies (1)

### Named in the type

- [Definition 5.4 · Density for a finite exponential tilt](../results/DirectedPolymer.finiteEnvironmentTiltDensity.md) · definition · `DirectedPolymer.finiteEnvironmentTiltDensity` · [map](DirectedPolymer.finiteEnvironmentTiltDensity.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
