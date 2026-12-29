# Theorem 9.26 · Renewal equation at the first gap — dependency map

[Interactive map](DirectedPolymer.renewalMassFunction_eq_sum_first_gap.html) · [Dependency data](DirectedPolymer.renewalMassFunction_eq_sum_first_gap.json) · [Theorem 9.26 · Renewal equation at the first gap](../results/DirectedPolymer.renewalMassFunction_eq_sum_first_gap.md)

## Using the theorem

```lean
import DirectedPolymer.Renewal.Equations
#check DirectedPolymer.renewalMassFunction_eq_sum_first_gap
```

One import loads the prerequisites. For the renewal mass use positive gaps and m ≤ n. In a homogeneous convolution inequality, the value at j is compared with earlier values weighted by q at gaps from 1 through j.

For m < n, split at the first gap. Evaluate the remaining renewal mass from the end of that gap to n.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Splitting at the first gap” uses “Renewal mass between two times”.

“Renewal mass between two times” uses “Convolution with a prescribed number of gaps”.

## All indexed dependencies (2)

### Named in the type

- [Definition 9.1 · Renewal mass between two times](../results/DirectedPolymer.renewalMassFunction.md) · definition · `DirectedPolymer.renewalMassFunction` · [map](DirectedPolymer.renewalMassFunction.md)

### Through terms in the type

- [Definition 9.4 · Convolution with a prescribed number of gaps](../results/DirectedPolymer.renewalKernelConvolution.md) · definition · `DirectedPolymer.renewalKernelConvolution` · [map](DirectedPolymer.renewalKernelConvolution.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
