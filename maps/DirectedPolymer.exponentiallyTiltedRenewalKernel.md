# Definition 9.6 · Normalization of exponentially tilted gap weights — dependency map

[Interactive map](DirectedPolymer.exponentiallyTiltedRenewalKernel.html) · [Dependency data](DirectedPolymer.exponentiallyTiltedRenewalKernel.json) · [Definition 9.6 · Normalization of exponentially tilted gap weights](../results/DirectedPolymer.exponentiallyTiltedRenewalKernel.md)

## Using the definition

```lean
import DirectedPolymer.Renewal.BasicEstimates
#check DirectedPolymer.exponentiallyTiltedRenewalKernel
```

One import loads the prerequisites. A positive gap advances the time by at least one. Homogeneous weights are independent of the starting time. Defective weights here are nonnegative with sum strictly less than one.

For nonnegative gap weights, multiply each weight at gap length r by exp(br). Divide by the sum of the tilted weights, assumed finite and strictly positive.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“The tilted kernel has mass one” uses “Normalizing an exponential tilt”.

## All indexed dependencies (0)

No earlier indexed library dependency.

## Used by (1)

### Renewal equations and second moments

- [Theorem 9.11 · Total mass of the normalized tilted kernel](../results/DirectedPolymer.exponentiallyTiltedRenewalKernel_nonneg_summable_and_tsum.md) · theorem · `DirectedPolymer.exponentiallyTiltedRenewalKernel_nonneg_summable_and_tsum` · [map](DirectedPolymer.exponentiallyTiltedRenewalKernel_nonneg_summable_and_tsum.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
