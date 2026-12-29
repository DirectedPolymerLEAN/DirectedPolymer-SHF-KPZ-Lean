# Definition 18.4 · Monomial indexed by a finite set — dependency map

[Interactive map](DirectedPolymer.chaosMonomial.html) · [Dependency data](DirectedPolymer.chaosMonomial.json) · [Definition 18.4 · Monomial indexed by a finite set](../results/DirectedPolymer.chaosMonomial.md)

## Using the definition

```lean
import DirectedPolymer.PolynomialChaos.ChaosMonomial
#check DirectedPolymer.chaosMonomial
```

One import loads the prerequisites. The definition uses a real field indexed by the stated coordinate set. The square-integrability and convergence requirements of an expansion are explicit in its definition.

Multiply the variables ξ_i over the finite set A, using one factor per site. For the empty set the product is one.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Polynomial chaos in mean square” uses “The monomial associated with a finite set”.

“Orthogonality of monomials on different sets” uses “The monomial associated with a finite set”.

## All indexed dependencies (0)

No earlier indexed library dependency.

## Used by (15)

### Polynomial chaos and the polymer expansion

- [Theorem 18.10 · Approximation by finite sets of coordinates](../results/DirectedPolymer.HasPolynomialChaos.tendsto_powerset.md) · theorem · `DirectedPolymer.HasPolynomialChaos.tendsto_powerset` · [map](DirectedPolymer.HasPolynomialChaos.tendsto_powerset.md)
- [Theorem 18.12 · Conditional expectation given selected coordinates](../results/DirectedPolymer.HasPolynomialChaos.condExp.md) · theorem · `DirectedPolymer.HasPolynomialChaos.condExp` · [map](DirectedPolymer.HasPolynomialChaos.condExp.md)
- [Theorem 18.14 · Covariance after independent resampling](../results/DirectedPolymer.HasPolynomialChaos.resample.md) · theorem · `DirectedPolymer.HasPolynomialChaos.resample` · [map](DirectedPolymer.HasPolynomialChaos.resample.md)
- [Theorem 18.8 · Covariance for two fields coupled at each site](../results/DirectedPolymer.HasPolynomialChaos.integral_mul.md) · theorem · `DirectedPolymer.HasPolynomialChaos.integral_mul` · [map](DirectedPolymer.HasPolynomialChaos.integral_mul.md)
- [Theorem 18.13 · Decomposition into homogeneous components](../results/DirectedPolymer.HasPolynomialChaos.exists_homogeneous.md) · theorem · `DirectedPolymer.HasPolynomialChaos.exists_homogeneous` · [map](DirectedPolymer.HasPolynomialChaos.exists_homogeneous.md)
- [Theorem 18.6 · Weighted square-summability criterion for polynomial chaos](../results/DirectedPolymer.exists_hasPolynomialChaos_iff.md) · theorem · `DirectedPolymer.exists_hasPolynomialChaos_iff` · [map](DirectedPolymer.exists_hasPolynomialChaos_iff.md)
- [Theorem 18.15 · Expansion of weighted sums of products](../results/DirectedPolymer.hasPolynomialChaos_sum_prod_one_add.md) · theorem · `DirectedPolymer.hasPolynomialChaos_sum_prod_one_add` · [map](DirectedPolymer.hasPolynomialChaos_sum_prod_one_add.md)
- [Theorem 18.17 · Expansion for a random set of bounded size](../results/DirectedPolymer.randomSet_partitionFunction_chaos.md) · theorem · `DirectedPolymer.randomSet_partitionFunction_chaos` · [map](DirectedPolymer.randomSet_partitionFunction_chaos.md)
- [Theorem 18.7 · Mean and second moment from the coefficients](../results/DirectedPolymer.HasPolynomialChaos.moments.md) · theorem · `DirectedPolymer.HasPolynomialChaos.moments` · [map](DirectedPolymer.HasPolynomialChaos.moments.md)
- [Theorem 18.5 · Orthogonality of monomials on different sets](../results/DirectedPolymer.integral_chaosMonomial_mul.md) · theorem · `DirectedPolymer.integral_chaosMonomial_mul` · [map](DirectedPolymer.integral_chaosMonomial_mul.md)
- [Definition 18.1 · Polynomial chaos in mean square](../results/DirectedPolymer.HasPolynomialChaos.md) · definition · `DirectedPolymer.HasPolynomialChaos` · [map](DirectedPolymer.HasPolynomialChaos.md)
- [Theorem 18.11 · Projection onto a family of monomials](../results/DirectedPolymer.HasPolynomialChaos.restrict.md) · theorem · `DirectedPolymer.HasPolynomialChaos.restrict` · [map](DirectedPolymer.HasPolynomialChaos.restrict.md)
- [Theorem 18.3 · Second moment at a fixed degree of the polymer expansion](../results/DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment` · [map](DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md)
- [Theorem 18.2 · Polynomial chaos expansion of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.md) · theorem · `DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos` · [map](DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.md)
- [Theorem 18.9 · Uniqueness of coefficients for monomials with positive second moment](../results/DirectedPolymer.HasPolynomialChaos.ae_eq_iff.md) · theorem · `DirectedPolymer.HasPolynomialChaos.ae_eq_iff` · [map](DirectedPolymer.HasPolynomialChaos.ae_eq_iff.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
