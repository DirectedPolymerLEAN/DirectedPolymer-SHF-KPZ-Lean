# Theorem 9.14 · Renewal count bounded by the time horizon — dependency map

[Interactive map](DirectedPolymer.renewalCount_le_horizon.html) · [Dependency data](DirectedPolymer.renewalCount_le_horizon.json) · [Theorem 9.14 · Renewal count bounded by the time horizon](../results/DirectedPolymer.renewalCount_le_horizon.md)

## Using the theorem

```lean
import DirectedPolymer.Renewal.Counts
#check DirectedPolymer.renewalCount_le_horizon
```

One import loads the prerequisites. Let the gaps be independent with a common law K on the positive integers. The count excludes the initial time and includes renewals exactly at the horizon.

The count cannot exceed the integer horizon.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“The count is bounded by the horizon” uses “Number of positive renewal times”.

## All indexed dependencies (1)

### Named in the type

- [Definition 9.13 · Number of positive renewal times](../results/DirectedPolymer.renewalCount.md) · definition · `DirectedPolymer.renewalCount` · [map](DirectedPolymer.renewalCount.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
