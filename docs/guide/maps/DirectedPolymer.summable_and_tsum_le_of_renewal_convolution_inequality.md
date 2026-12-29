# Theorem 9.31 · Summability from a renewal inequality — dependency map

[Interactive map](DirectedPolymer.summable_and_tsum_le_of_renewal_convolution_inequality.html) · [Dependency data](DirectedPolymer.summable_and_tsum_le_of_renewal_convolution_inequality.json) · [Theorem 9.31 · Summability from a renewal inequality](../results/DirectedPolymer.summable_and_tsum_le_of_renewal_convolution_inequality.md)

## Using the theorem

```lean
import DirectedPolymer.Renewal.Equations
#check DirectedPolymer.summable_and_tsum_le_of_renewal_convolution_inequality
```

One import loads the prerequisites. For the renewal mass use positive gaps and m ≤ n. In a homogeneous convolution inequality, the value at j is compared with earlier values weighted by q at gaps from 1 through j.

Let a, b and q be nonnegative sequences with a ≤ b + q ∗ a, where the convolution uses positive gaps. If b and q are summable and the sum of q is less than one, then a is summable and its sum is at most the sum of b divided by one minus the sum of q.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

No path to or from another indexed declaration.

## All indexed dependencies (0)

No earlier indexed library dependency.

## Used by (0)

No other indexed library entry reaches this theorem.

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
