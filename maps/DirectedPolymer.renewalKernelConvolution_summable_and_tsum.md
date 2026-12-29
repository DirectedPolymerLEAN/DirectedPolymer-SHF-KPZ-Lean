# Theorem 9.9 · Total mass of a convolution power — dependency map

[Interactive map](DirectedPolymer.renewalKernelConvolution_summable_and_tsum.html) · [Dependency data](DirectedPolymer.renewalKernelConvolution_summable_and_tsum.json) · [Theorem 9.9 · Total mass of a convolution power](../results/DirectedPolymer.renewalKernelConvolution_summable_and_tsum.md)

## Using the theorem

```lean
import DirectedPolymer.Renewal.BasicEstimates
#check DirectedPolymer.renewalKernelConvolution_summable_and_tsum
```

One import loads the prerequisites. A positive gap advances the time by at least one. Homogeneous weights are independent of the starting time. Defective weights here are nonnegative with sum strictly less than one.

For summable real gap weights independent of the starting time, the convolution of order k is summable over all lengths. Its sum is the kth power of the sum of the gap weights.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Total mass of a convolution power” uses “Convolution with a prescribed number of gaps”.

## All indexed dependencies (1)

### Named in the type

- [Definition 9.4 · Convolution with a prescribed number of gaps](../results/DirectedPolymer.renewalKernelConvolution.md) · definition · `DirectedPolymer.renewalKernelConvolution` · [map](DirectedPolymer.renewalKernelConvolution.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
