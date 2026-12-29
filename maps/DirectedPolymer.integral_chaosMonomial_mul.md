# Theorem 18.5 · Orthogonality of monomials on different sets — dependency map

[Interactive map](DirectedPolymer.integral_chaosMonomial_mul.html) · [Dependency data](DirectedPolymer.integral_chaosMonomial_mul.json) · [Theorem 18.5 · Orthogonality of monomials on different sets](../results/DirectedPolymer.integral_chaosMonomial_mul.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC1_1
#check DirectedPolymer.integral_chaosMonomial_mul
```

One import loads the prerequisites. For the orthogonal expansion use centered, square-integrable coordinates, independent across sites. Paired fields can be dependent at the same site.

For two centered square-integrable fields whose pairs are independent across sites, the monomials are square integrable. The mean of their product is zero for different sets. For equal sets it is the product of the within-site covariances.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Orthogonality of monomials on different sets” uses “The monomial associated with a finite set”.

## All indexed dependencies (1)

### Named in the type

- [Definition 18.4 · Monomial indexed by a finite set](../results/DirectedPolymer.chaosMonomial.md) · definition · `DirectedPolymer.chaosMonomial` · [map](DirectedPolymer.chaosMonomial.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 18.13 · Decomposition into homogeneous components](../results/DirectedPolymer.HasPolynomialChaos.exists_homogeneous.md) · theorem · `DirectedPolymer.HasPolynomialChaos.exists_homogeneous` · [map](DirectedPolymer.HasPolynomialChaos.exists_homogeneous.md)
- [Theorem 18.8 · Covariance for two fields coupled at each site](../results/DirectedPolymer.HasPolynomialChaos.integral_mul.md) · theorem · `DirectedPolymer.HasPolynomialChaos.integral_mul` · [map](DirectedPolymer.HasPolynomialChaos.integral_mul.md)
- [Theorem 18.7 · Mean and second moment from the coefficients](../results/DirectedPolymer.HasPolynomialChaos.moments.md) · theorem · `DirectedPolymer.HasPolynomialChaos.moments` · [map](DirectedPolymer.HasPolynomialChaos.moments.md)
- [Theorem 18.11 · Projection onto a family of monomials](../results/DirectedPolymer.HasPolynomialChaos.restrict.md) · theorem · `DirectedPolymer.HasPolynomialChaos.restrict` · [map](DirectedPolymer.HasPolynomialChaos.restrict.md)
- [Theorem 18.6 · Weighted square-summability criterion for polynomial chaos](../results/DirectedPolymer.exists_hasPolynomialChaos_iff.md) · theorem · `DirectedPolymer.exists_hasPolynomialChaos_iff` · [map](DirectedPolymer.exists_hasPolynomialChaos_iff.md)
- [Theorem 18.15 · Expansion of weighted sums of products](../results/DirectedPolymer.hasPolynomialChaos_sum_prod_one_add.md) · theorem · `DirectedPolymer.hasPolynomialChaos_sum_prod_one_add` · [map](DirectedPolymer.hasPolynomialChaos_sum_prod_one_add.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
