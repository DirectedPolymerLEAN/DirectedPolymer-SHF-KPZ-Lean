# Theorem 9.21 · Transform bound from a fractional gap moment — dependency map

[Interactive map](DirectedPolymer.renewalCountLaplaceTransform_le_of_finite_gap_moment.html) · [Dependency data](DirectedPolymer.renewalCountLaplaceTransform_le_of_finite_gap_moment.json) · [Theorem 9.21 · Transform bound from a fractional gap moment](../results/DirectedPolymer.renewalCountLaplaceTransform_le_of_finite_gap_moment.md)

## Using the theorem

```lean
import DirectedPolymer.Renewal.Counts
#check DirectedPolymer.renewalCountLaplaceTransform_le_of_finite_gap_moment
```

One import loads the prerequisites. The gap R has finite moment of order q, where 0 < q ≤ 1.

Write R for one gap. Suppose 0 < q ≤ 1 and the moment of order q of R is finite. For penalty a ≥ 0, horizon n ≥ 1 and integer 0 ≤ k ≤ n, the Laplace transform E[exp(−aNₙ)] is at most exp(−ak) + k E[R^q]/n^q.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Transform bound from a fractional gap moment” uses “Fractional power of a finite sum”.

“Transform bound from a fractional gap moment” uses “Laplace transform of the renewal count”.

“Laplace transform of the renewal count” uses “Number of positive renewal times”.

## All indexed dependencies (3)

### Named in the type

- [Definition 9.3 · Laplace transform of the renewal count](../results/DirectedPolymer.renewalCountLaplaceTransform.md) · definition · `DirectedPolymer.renewalCountLaplaceTransform` · [map](DirectedPolymer.renewalCountLaplaceTransform.md)

### Through terms in the type

- [Definition 9.13 · Number of positive renewal times](../results/DirectedPolymer.renewalCount.md) · definition · `DirectedPolymer.renewalCount` · [map](DirectedPolymer.renewalCount.md)

### Additional ingredients in the proof

- [Theorem 7.1 · Fractional power of a finite sum](../results/DirectedPolymer.rpow_sum_abs_le_sum_rpow_abs.md) · theorem · `DirectedPolymer.rpow_sum_abs_le_sum_rpow_abs` · [map](DirectedPolymer.rpow_sum_abs_le_sum_rpow_abs.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
