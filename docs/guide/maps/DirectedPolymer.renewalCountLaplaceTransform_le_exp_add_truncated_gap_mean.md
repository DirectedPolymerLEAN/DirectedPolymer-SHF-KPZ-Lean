# Theorem 9.22 · Transform bound from a truncated gap mean — dependency map

[Interactive map](DirectedPolymer.renewalCountLaplaceTransform_le_exp_add_truncated_gap_mean.html) · [Dependency data](DirectedPolymer.renewalCountLaplaceTransform_le_exp_add_truncated_gap_mean.json) · [Theorem 9.22 · Transform bound from a truncated gap mean](../results/DirectedPolymer.renewalCountLaplaceTransform_le_exp_add_truncated_gap_mean.md)

## Using the theorem

```lean
import DirectedPolymer.Renewal.Counts
#check DirectedPolymer.renewalCountLaplaceTransform_le_exp_add_truncated_gap_mean
```

One import loads the prerequisites. No moment assumption on the gap R is needed. The truncated gap is bounded by n.

Write R for one gap. For penalty a ≥ 0, horizon n ≥ 1 and integer 0 ≤ k ≤ n, the Laplace transform E[exp(−aNₙ)] is at most exp(−ak) + (k/n) E[min(R,n)].

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Transform bound from a truncated gap mean” uses “Laplace transform of the renewal count”.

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
