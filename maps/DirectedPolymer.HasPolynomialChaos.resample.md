# Theorem 18.14 · Covariance after independent resampling — dependency map

[Interactive map](DirectedPolymer.HasPolynomialChaos.resample.html) · [Dependency data](DirectedPolymer.HasPolynomialChaos.resample.json) · [Theorem 18.14 · Covariance after independent resampling](../results/DirectedPolymer.HasPolynomialChaos.resample.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC2_4
#check DirectedPolymer.HasPolynomialChaos.resample
```

One import loads the prerequisites. At each site use a centered square-integrable variable, an independent copy with the same law and a measurable selector independent of the pair. The selector chooses the copy with probability δ. Assume independence of the triples across sites and the given expansion.

Independently at each site, replace its variable by an independent copy with probability δ. The resampled expansion exists and has the same variance. Its covariance with the original is the sum over k ≥ 1 of (1 − δ)^k times the second moment of degree k.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Covariance after independent resampling” shares an internal proof step with “Covariance for two fields coupled at each site”. The public counterpart is outside the dependency count.

“Covariance after independent resampling” shares an internal proof step with “Mean and second moment from the coefficients”. The public counterpart is outside the dependency count.

“Covariance after independent resampling” uses “Polynomial chaos in mean square”.

## All indexed dependencies (2)

### Named in the type

- [Definition 18.1 · Polynomial chaos in mean square](../results/DirectedPolymer.HasPolynomialChaos.md) · definition · `DirectedPolymer.HasPolynomialChaos` · [map](DirectedPolymer.HasPolynomialChaos.md)

### Through terms in the type

- [Definition 18.4 · Monomial indexed by a finite set](../results/DirectedPolymer.chaosMonomial.md) · definition · `DirectedPolymer.chaosMonomial` · [map](DirectedPolymer.chaosMonomial.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 18.8 · Covariance for two fields coupled at each site](../results/DirectedPolymer.HasPolynomialChaos.integral_mul.md) · theorem · `DirectedPolymer.HasPolynomialChaos.integral_mul` · [map](DirectedPolymer.HasPolynomialChaos.integral_mul.md)
- [Theorem 18.7 · Mean and second moment from the coefficients](../results/DirectedPolymer.HasPolynomialChaos.moments.md) · theorem · `DirectedPolymer.HasPolynomialChaos.moments` · [map](DirectedPolymer.HasPolynomialChaos.moments.md)
- [Theorem 18.6 · Weighted square-summability criterion for polynomial chaos](../results/DirectedPolymer.exists_hasPolynomialChaos_iff.md) · theorem · `DirectedPolymer.exists_hasPolynomialChaos_iff` · [map](DirectedPolymer.exists_hasPolynomialChaos_iff.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
