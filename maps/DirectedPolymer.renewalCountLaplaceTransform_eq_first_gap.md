# Theorem 9.19 · First-gap decomposition of the renewal count transform — dependency map

[Interactive map](DirectedPolymer.renewalCountLaplaceTransform_eq_first_gap.html) · [Dependency data](DirectedPolymer.renewalCountLaplaceTransform_eq_first_gap.json) · [Theorem 9.19 · First-gap decomposition of the renewal count transform](../results/DirectedPolymer.renewalCountLaplaceTransform_eq_first_gap.md)

## Using the theorem

```lean
import DirectedPolymer.Renewal.Counts
#check DirectedPolymer.renewalCountLaplaceTransform_eq_first_gap
```

One import loads the prerequisites. Let the gaps be independent with a common law K on the positive integers. The count excludes the initial time and includes renewals exactly at the horizon.

The transform equals the probability that the first gap exceeds n, plus a sum over gaps r ≤ n. Each summand is the gap probability times exp(−a) times the transform at horizon n − r, where a is the penalty.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Splitting the transform at the first gap” uses “Laplace transform of the renewal count”.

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
