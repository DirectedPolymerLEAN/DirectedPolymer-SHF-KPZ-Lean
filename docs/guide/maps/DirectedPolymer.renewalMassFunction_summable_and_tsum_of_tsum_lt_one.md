# Theorem 9.2 · Total renewal mass for a defective renewal law — dependency map

[Interactive map](DirectedPolymer.renewalMassFunction_summable_and_tsum_of_tsum_lt_one.html) · [Dependency data](DirectedPolymer.renewalMassFunction_summable_and_tsum_of_tsum_lt_one.json) · [Theorem 9.2 · Total renewal mass for a defective renewal law](../results/DirectedPolymer.renewalMassFunction_summable_and_tsum_of_tsum_lt_one.md)

## Using the theorem

```lean
import DirectedPolymer.Renewal.BasicEstimates
#check DirectedPolymer.renewalMassFunction_summable_and_tsum_of_tsum_lt_one
```

One import loads the prerequisites. A positive gap advances the time by at least one. Homogeneous weights are independent of the starting time. Defective weights here are nonnegative with sum strictly less than one.

For homogeneous nonnegative weights with total mass strictly less than one, the total renewal mass is the reciprocal of one minus that mass.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Summing the renewal mass in the defective case” uses “Renewal mass between two times”.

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
