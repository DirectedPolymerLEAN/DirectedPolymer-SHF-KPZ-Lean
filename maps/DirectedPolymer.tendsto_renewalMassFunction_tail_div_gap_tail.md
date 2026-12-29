# Theorem 4.20 · Tail of a defective renewal measure — dependency map

[Interactive map](DirectedPolymer.tendsto_renewalMassFunction_tail_div_gap_tail.html) · [Dependency data](DirectedPolymer.tendsto_renewalMassFunction_tail_div_gap_tail.json) · [Theorem 4.20 · Tail of a defective renewal measure](../results/DirectedPolymer.tendsto_renewalMassFunction_tail_div_gap_tail.md)

## Using the theorem

```lean
import DirectedPolymer.MeanSquareConvergenceRate
#check DirectedPolymer.tendsto_renewalMassFunction_tail_div_gap_tail
```

One import loads the prerequisites. Take nonnegative summable gap weights qⱼ, j ≥ 1, of total mass b < 1. Let Qₙ sum qⱼ over j > n. Assume Qₙ₊₁/Qₙ tends to 1 and Q at the integer part of n/2 is eventually at most C Qₙ for some C > 0.

Take nonnegative summable gap weights qⱼ, j ≥ 1, of total mass b < 1. Let Qₙ sum qⱼ over j > n. Assume Qₙ₊₁/Qₙ tends to 1 and Q at the integer part of n/2 is eventually at most C Qₙ for some C > 0. Write Uₖ for the renewal mass at distance k from m, including U₀ = 1. The sum of Uₖ over k > n divided by Qₙ tends to 1/(1 − b)² as n tends to infinity.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Strict tail of a defective renewal measure” uses “Splitting at the last gap”.

“Splitting at the last gap” uses “Renewal mass between two times”.

## All indexed dependencies (3)

### Named in the type

- [Definition 9.1 · Renewal mass between two times](../results/DirectedPolymer.renewalMassFunction.md) · definition · `DirectedPolymer.renewalMassFunction` · [map](DirectedPolymer.renewalMassFunction.md)

### Through terms in the type

- [Definition 9.4 · Convolution with a prescribed number of gaps](../results/DirectedPolymer.renewalKernelConvolution.md) · definition · `DirectedPolymer.renewalKernelConvolution` · [map](DirectedPolymer.renewalKernelConvolution.md)

### Additional ingredients in the proof

- [Theorem 9.27 · Renewal equation at the last gap](../results/DirectedPolymer.renewalMassFunction_eq_sum_last_gap.md) · theorem · `DirectedPolymer.renewalMassFunction_eq_sum_last_gap` · [map](DirectedPolymer.renewalMassFunction_eq_sum_last_gap.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 4.22 · Two-sided power bounds for the mean squared error](../results/DirectedPolymer.normalizedPointToPlane_mean_square_error_two_sided_of_memLp.md) · theorem · `DirectedPolymer.normalizedPointToPlane_mean_square_error_two_sided_of_memLp` · [map](DirectedPolymer.normalizedPointToPlane_mean_square_error_two_sided_of_memLp.md)
- [Theorem 4.21 · Asymptotic ratio of the mean squared error to the tail sum of collision probabilities](../results/DirectedPolymer.normalizedPointToPlane_tendsto_mean_square_error_div_collision_tail.md) · theorem · `DirectedPolymer.normalizedPointToPlane_tendsto_mean_square_error_div_collision_tail` · [map](DirectedPolymer.normalizedPointToPlane_tendsto_mean_square_error_div_collision_tail.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
