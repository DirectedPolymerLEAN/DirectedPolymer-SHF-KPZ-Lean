# Theorem 9.17 · Monotonicity of the renewal count transform in time — dependency map

[Interactive map](DirectedPolymer.renewalCountLaplaceTransform_antitone_horizon.html) · [Dependency data](DirectedPolymer.renewalCountLaplaceTransform_antitone_horizon.json) · [Theorem 9.17 · Monotonicity of the renewal count transform in time](../results/DirectedPolymer.renewalCountLaplaceTransform_antitone_horizon.md)

## Using the theorem

```lean
import DirectedPolymer.Renewal.Counts
#check DirectedPolymer.renewalCountLaplaceTransform_antitone_horizon
```

One import loads the prerequisites. Let the gaps be independent with a common law K on the positive integers. The count excludes the initial time and includes renewals exactly at the horizon.

For a fixed nonnegative penalty, the transform is nonincreasing as the horizon increases.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Monotonicity in the horizon” uses “Laplace transform of the renewal count”.

“Laplace transform of the renewal count” uses “Number of positive renewal times”.

## All indexed dependencies (2)

### Named in the type

- [Definition 9.3 · Laplace transform of the renewal count](../results/DirectedPolymer.renewalCountLaplaceTransform.md) · definition · `DirectedPolymer.renewalCountLaplaceTransform` · [map](DirectedPolymer.renewalCountLaplaceTransform.md)

### Through terms in the type

- [Definition 9.13 · Number of positive renewal times](../results/DirectedPolymer.renewalCount.md) · definition · `DirectedPolymer.renewalCount` · [map](DirectedPolymer.renewalCount.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
