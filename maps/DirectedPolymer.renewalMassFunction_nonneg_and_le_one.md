# Theorem 9.12 · Renewal mass bounds for kernels with row sums at most one — dependency map

[Interactive map](DirectedPolymer.renewalMassFunction_nonneg_and_le_one.html) · [Dependency data](DirectedPolymer.renewalMassFunction_nonneg_and_le_one.json) · [Theorem 9.12 · Renewal mass bounds for kernels with row sums at most one](../results/DirectedPolymer.renewalMassFunction_nonneg_and_le_one.md)

## Using the theorem

```lean
import DirectedPolymer.Renewal.BasicEstimates
#check DirectedPolymer.renewalMassFunction_nonneg_and_le_one
```

One import loads the prerequisites. Assume that each row of the renewal kernel is nonnegative and summable, with sum at most one.

The renewal mass lies between zero and one for every starting time and every nonnegative duration.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Renewal mass bounds for kernels with row sums at most one” uses “Renewal mass between two times”.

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
