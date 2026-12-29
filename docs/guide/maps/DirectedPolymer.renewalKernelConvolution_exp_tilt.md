# Theorem 9.5 · Effect of exponential tilting on convolution — dependency map

[Interactive map](DirectedPolymer.renewalKernelConvolution_exp_tilt.html) · [Dependency data](DirectedPolymer.renewalKernelConvolution_exp_tilt.json) · [Theorem 9.5 · Effect of exponential tilting on convolution](../results/DirectedPolymer.renewalKernelConvolution_exp_tilt.md)

## Using the theorem

```lean
import DirectedPolymer.Renewal
#check DirectedPolymer.renewalKernelConvolution_exp_tilt
```

One import loads the prerequisites. A kernel gives a real weight for each starting time and positive integer gap. Fix m ≤ n and the number of gaps k.

Multiply the kernel for each gap of length r by exp(br − a). For k gaps from m to n, with m ≤ n, this multiplies the entire convolution by exp(b(n − m) − ka).

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Effect of exponential tilting on convolution” uses “Convolution with a prescribed number of gaps”.

## All indexed dependencies (1)

### Named in the type

- [Definition 9.4 · Convolution with a prescribed number of gaps](../results/DirectedPolymer.renewalKernelConvolution.md) · definition · `DirectedPolymer.renewalKernelConvolution` · [map](DirectedPolymer.renewalKernelConvolution.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
