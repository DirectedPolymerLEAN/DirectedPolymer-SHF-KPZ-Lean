# Theorem 9.24 · Transform decay under power-law gap asymptotics — dependency map

[Interactive map](DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_gap_asymptotics.html) · [Dependency data](DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_gap_asymptotics.json) · [Theorem 9.24 · Transform decay under power-law gap asymptotics](../results/DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_gap_asymptotics.md)

## Using the theorem

```lean
import DirectedPolymer.Renewal.Counts
#check DirectedPolymer.tendsto_rpow_mul_renewalCountLaplaceTransform_of_gap_asymptotics
```

One import loads the prerequisites. Use a fixed law on positive integer gaps. In the two limit statements the penalty varies with the integer horizon. All exponents and the coefficient c stay fixed.

Suppose the probability of a gap of length r is asymptotic to b r^(−p) as r grows, with b > 0 and p ≥ 2. Fix c > 0 and 0 < δ₁ < δ₂ < 1. With penalty c n^(−δ₁), the transform at horizon n multiplied by n^(1−δ₂) tends to zero.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Decay under power-law gap asymptotics” uses “Fractional power of a finite sum”.

“Decay under power-law gap asymptotics” uses “Laplace transform of the renewal count”.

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
