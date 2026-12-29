# Theorem 18.13 · Decomposition into homogeneous components — dependency map

[Interactive map](DirectedPolymer.HasPolynomialChaos.exists_homogeneous.html) · [Dependency data](DirectedPolymer.HasPolynomialChaos.exists_homogeneous.json) · [Theorem 18.13 · Decomposition into homogeneous components](../results/DirectedPolymer.HasPolynomialChaos.exists_homogeneous.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC2_3
#check DirectedPolymer.HasPolynomialChaos.exists_homogeneous
```

One import loads the prerequisites. For the orthogonal expansion use centered, square-integrable coordinates, independent across sites. Paired fields can be dependent at the same site.

Collect the terms of each degree k. The components are mutually orthogonal and the sums through degree K converge in mean square as K increases. The mean squared error is the sum of the second moments above K.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Decomposition into homogeneous components” shares an internal proof step with “Orthogonality of monomials on different sets”. The public counterpart is outside the dependency count.

“Decomposition into homogeneous components” shares an internal proof step with “Mean and second moment from the coefficients”. The public counterpart is outside the dependency count.

“Decomposition into homogeneous components” uses “Polynomial chaos in mean square”.

## All indexed dependencies (2)

### Named in the type

- [Definition 18.1 · Polynomial chaos in mean square](../results/DirectedPolymer.HasPolynomialChaos.md) · definition · `DirectedPolymer.HasPolynomialChaos` · [map](DirectedPolymer.HasPolynomialChaos.md)

### Through terms in the type

- [Definition 18.4 · Monomial indexed by a finite set](../results/DirectedPolymer.chaosMonomial.md) · definition · `DirectedPolymer.chaosMonomial` · [map](DirectedPolymer.chaosMonomial.md)

## Used by (1)

### Polynomial chaos and the polymer expansion

- [Theorem 18.3 · Second moment at a fixed degree of the polymer expansion](../results/DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment` · [map](DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md)

## Common internal steps outside the counts

- [Theorem 18.9 · Uniqueness of coefficients for monomials with positive second moment](../results/DirectedPolymer.HasPolynomialChaos.ae_eq_iff.md) · theorem · `DirectedPolymer.HasPolynomialChaos.ae_eq_iff` · [map](DirectedPolymer.HasPolynomialChaos.ae_eq_iff.md)
- [Theorem 18.7 · Mean and second moment from the coefficients](../results/DirectedPolymer.HasPolynomialChaos.moments.md) · theorem · `DirectedPolymer.HasPolynomialChaos.moments` · [map](DirectedPolymer.HasPolynomialChaos.moments.md)
- [Theorem 18.5 · Orthogonality of monomials on different sets](../results/DirectedPolymer.integral_chaosMonomial_mul.md) · theorem · `DirectedPolymer.integral_chaosMonomial_mul` · [map](DirectedPolymer.integral_chaosMonomial_mul.md)
- [Theorem 18.17 · Expansion for a random set of bounded size](../results/DirectedPolymer.randomSet_partitionFunction_chaos.md) · theorem · `DirectedPolymer.randomSet_partitionFunction_chaos` · [map](DirectedPolymer.randomSet_partitionFunction_chaos.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
