# Theorem 9.28 · Comparison of renewal masses — dependency map

[Interactive map](DirectedPolymer.renewalMassFunction_mono.html) · [Dependency data](DirectedPolymer.renewalMassFunction_mono.json) · [Theorem 9.28 · Comparison of renewal masses](../results/DirectedPolymer.renewalMassFunction_mono.md)

## Using the theorem

```lean
import DirectedPolymer.Renewal.Equations
#check DirectedPolymer.renewalMassFunction_mono
```

One import loads the prerequisites. For the renewal mass use positive gaps and m ≤ n. In a homogeneous convolution inequality, the value at j is compared with earlier values weighted by q at gaps from 1 through j.

The renewal masses of two nonnegative kernels are ordered whenever the kernels are ordered pointwise.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Comparison of renewal masses” uses “Comparison of convolution powers”.

“Comparison of renewal masses” uses “Renewal mass between two times”.

“Comparison of convolution powers” uses “Convolution with a prescribed number of gaps”.

“Renewal mass between two times” uses “Convolution with a prescribed number of gaps”.

## All indexed dependencies (3)

### Named in the type

- [Definition 9.1 · Renewal mass between two times](../results/DirectedPolymer.renewalMassFunction.md) · definition · `DirectedPolymer.renewalMassFunction` · [map](DirectedPolymer.renewalMassFunction.md)

### Through terms in the type

- [Definition 9.4 · Convolution with a prescribed number of gaps](../results/DirectedPolymer.renewalKernelConvolution.md) · definition · `DirectedPolymer.renewalKernelConvolution` · [map](DirectedPolymer.renewalKernelConvolution.md)

### Additional ingredients in the proof

- [Theorem 9.8 · Comparison of convolution powers](../results/DirectedPolymer.renewalKernelConvolution_mono.md) · theorem · `DirectedPolymer.renewalKernelConvolution_mono` · [map](DirectedPolymer.renewalKernelConvolution_mono.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
