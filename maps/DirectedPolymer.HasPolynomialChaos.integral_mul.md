# Theorem 18.8 · Covariance for two fields coupled at each site — dependency map

[Interactive map](DirectedPolymer.HasPolynomialChaos.integral_mul.html) · [Dependency data](DirectedPolymer.HasPolynomialChaos.integral_mul.json) · [Theorem 18.8 · Covariance for two fields coupled at each site](../results/DirectedPolymer.HasPolynomialChaos.integral_mul.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC1_4
#check DirectedPolymer.HasPolynomialChaos.integral_mul
```

One import loads the prerequisites. For the orthogonal expansion use centered, square-integrable coordinates, independent across sites. Paired fields can be dependent at the same site.

For expansions in two centered fields with independent pairs across sites, match the same set in both expansions. Sum the products of the two coefficients times the product of the within-site covariances. This gives the mixed moment, or the covariance if the empty set is omitted.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Covariance for two fields coupled at each site” uses “Polynomial chaos in mean square”.

“Covariance for two fields coupled at each site” shares an internal proof step with “Orthogonality of monomials on different sets”. The public counterpart is outside the dependency count.

“Polynomial chaos in mean square” uses “The monomial associated with a finite set”.

## All indexed dependencies (2)

### Named in the type

- [Definition 18.1 · Polynomial chaos in mean square](../results/DirectedPolymer.HasPolynomialChaos.md) · definition · `DirectedPolymer.HasPolynomialChaos` · [map](DirectedPolymer.HasPolynomialChaos.md)

### Through terms in the type

- [Definition 18.4 · Monomial indexed by a finite set](../results/DirectedPolymer.chaosMonomial.md) · definition · `DirectedPolymer.chaosMonomial` · [map](DirectedPolymer.chaosMonomial.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 18.14 · Covariance after independent resampling](../results/DirectedPolymer.HasPolynomialChaos.resample.md) · theorem · `DirectedPolymer.HasPolynomialChaos.resample` · [map](DirectedPolymer.HasPolynomialChaos.resample.md)
- [Theorem 18.5 · Orthogonality of monomials on different sets](../results/DirectedPolymer.integral_chaosMonomial_mul.md) · theorem · `DirectedPolymer.integral_chaosMonomial_mul` · [map](DirectedPolymer.integral_chaosMonomial_mul.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
