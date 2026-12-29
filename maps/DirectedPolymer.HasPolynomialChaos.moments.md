# Theorem 18.7 · Mean and second moment from the coefficients — dependency map

[Interactive map](DirectedPolymer.HasPolynomialChaos.moments.html) · [Dependency data](DirectedPolymer.HasPolynomialChaos.moments.json) · [Theorem 18.7 · Mean and second moment from the coefficients](../results/DirectedPolymer.HasPolynomialChaos.moments.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC1_3
#check DirectedPolymer.HasPolynomialChaos.moments
```

One import loads the prerequisites. For the orthogonal expansion use centered, square-integrable coordinates, independent across sites. Paired fields can be dependent at the same site.

The mean equals the empty-set coefficient. The second moment is the sum of the weighted squares of the coefficients. Removing the empty set gives the variance. Each square is weighted by the product of the coordinate variances over its set.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Mean and second moment from the coefficients” uses “Polynomial chaos in mean square”.

“Mean and second moment from the coefficients” shares an internal proof step with “Orthogonality of monomials on different sets”. The public counterpart is outside the dependency count.

“Polynomial chaos in mean square” uses “The monomial associated with a finite set”.

## All indexed dependencies (2)

### Named in the type

- [Definition 18.1 · Polynomial chaos in mean square](../results/DirectedPolymer.HasPolynomialChaos.md) · definition · `DirectedPolymer.HasPolynomialChaos` · [map](DirectedPolymer.HasPolynomialChaos.md)

### Through terms in the type

- [Definition 18.4 · Monomial indexed by a finite set](../results/DirectedPolymer.chaosMonomial.md) · definition · `DirectedPolymer.chaosMonomial` · [map](DirectedPolymer.chaosMonomial.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 18.9 · Uniqueness of coefficients for monomials with positive second moment](../results/DirectedPolymer.HasPolynomialChaos.ae_eq_iff.md) · theorem · `DirectedPolymer.HasPolynomialChaos.ae_eq_iff` · [map](DirectedPolymer.HasPolynomialChaos.ae_eq_iff.md)
- [Theorem 18.12 · Conditional expectation given selected coordinates](../results/DirectedPolymer.HasPolynomialChaos.condExp.md) · theorem · `DirectedPolymer.HasPolynomialChaos.condExp` · [map](DirectedPolymer.HasPolynomialChaos.condExp.md)
- [Theorem 18.13 · Decomposition into homogeneous components](../results/DirectedPolymer.HasPolynomialChaos.exists_homogeneous.md) · theorem · `DirectedPolymer.HasPolynomialChaos.exists_homogeneous` · [map](DirectedPolymer.HasPolynomialChaos.exists_homogeneous.md)
- [Theorem 18.14 · Covariance after independent resampling](../results/DirectedPolymer.HasPolynomialChaos.resample.md) · theorem · `DirectedPolymer.HasPolynomialChaos.resample` · [map](DirectedPolymer.HasPolynomialChaos.resample.md)
- [Theorem 18.11 · Projection onto a family of monomials](../results/DirectedPolymer.HasPolynomialChaos.restrict.md) · theorem · `DirectedPolymer.HasPolynomialChaos.restrict` · [map](DirectedPolymer.HasPolynomialChaos.restrict.md)
- [Theorem 18.15 · Expansion of weighted sums of products](../results/DirectedPolymer.hasPolynomialChaos_sum_prod_one_add.md) · theorem · `DirectedPolymer.hasPolynomialChaos_sum_prod_one_add` · [map](DirectedPolymer.hasPolynomialChaos_sum_prod_one_add.md)
- [Theorem 18.5 · Orthogonality of monomials on different sets](../results/DirectedPolymer.integral_chaosMonomial_mul.md) · theorem · `DirectedPolymer.integral_chaosMonomial_mul` · [map](DirectedPolymer.integral_chaosMonomial_mul.md)
- [Theorem 18.17 · Expansion for a random set of bounded size](../results/DirectedPolymer.randomSet_partitionFunction_chaos.md) · theorem · `DirectedPolymer.randomSet_partitionFunction_chaos` · [map](DirectedPolymer.randomSet_partitionFunction_chaos.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
