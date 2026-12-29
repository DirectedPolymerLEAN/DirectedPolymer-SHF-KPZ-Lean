# Theorem 18.15 · Expansion of weighted sums of products — dependency map

[Interactive map](DirectedPolymer.hasPolynomialChaos_sum_prod_one_add.html) · [Dependency data](DirectedPolymer.hasPolynomialChaos_sum_prod_one_add.json) · [Theorem 18.15 · Expansion of weighted sums of products](../results/DirectedPolymer.hasPolynomialChaos_sum_prod_one_add.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC3_1
#check DirectedPolymer.hasPolynomialChaos_sum_prod_one_add
```

One import loads the prerequisites. Use independent centered square-integrable coordinates. The absolute weight of each set, multiplied by the product over its coordinates of the square roots of one plus their variances, must be summable over the family. The family is indexed, so sets may repeat and the coefficients may have either sign.

Weight each finite set S by a real coefficient c and multiply the factors 1 + ξ_i over S. If the sum of |c| times the product of √(1 + v_i) over S is finite, the series converges absolutely almost surely. Its coefficient at A sums c over sets containing A, and its mean is the sum of c.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Expanding weighted sums of products” shares an internal proof step with “Orthogonality of monomials on different sets”. The public counterpart is outside the dependency count.

“Expanding weighted sums of products” shares an internal proof step with “Mean and second moment from the coefficients”. The public counterpart is outside the dependency count.

“Expanding weighted sums of products” uses “Polynomial chaos in mean square”.

## All indexed dependencies (2)

### Named in the type

- [Definition 18.1 · Polynomial chaos in mean square](../results/DirectedPolymer.HasPolynomialChaos.md) · definition · `DirectedPolymer.HasPolynomialChaos` · [map](DirectedPolymer.HasPolynomialChaos.md)

### Through terms in the type

- [Definition 18.4 · Monomial indexed by a finite set](../results/DirectedPolymer.chaosMonomial.md) · definition · `DirectedPolymer.chaosMonomial` · [map](DirectedPolymer.chaosMonomial.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 18.7 · Mean and second moment from the coefficients](../results/DirectedPolymer.HasPolynomialChaos.moments.md) · theorem · `DirectedPolymer.HasPolynomialChaos.moments` · [map](DirectedPolymer.HasPolynomialChaos.moments.md)
- [Theorem 18.5 · Orthogonality of monomials on different sets](../results/DirectedPolymer.integral_chaosMonomial_mul.md) · theorem · `DirectedPolymer.integral_chaosMonomial_mul` · [map](DirectedPolymer.integral_chaosMonomial_mul.md)
- [Theorem 18.17 · Expansion for a random set of bounded size](../results/DirectedPolymer.randomSet_partitionFunction_chaos.md) · theorem · `DirectedPolymer.randomSet_partitionFunction_chaos` · [map](DirectedPolymer.randomSet_partitionFunction_chaos.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
