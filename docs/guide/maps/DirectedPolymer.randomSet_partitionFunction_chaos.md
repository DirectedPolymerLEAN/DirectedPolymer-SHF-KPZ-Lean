# Theorem 18.17 · Expansion for a random set of bounded size — dependency map

[Interactive map](DirectedPolymer.randomSet_partitionFunction_chaos.html) · [Dependency data](DirectedPolymer.randomSet_partitionFunction_chaos.json) · [Theorem 18.17 · Expansion for a random set of bounded size](../results/DirectedPolymer.randomSet_partitionFunction_chaos.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC3_3
#check DirectedPolymer.randomSet_partitionFunction_chaos
```

One import loads the prerequisites. Use a probability mass function on the index set of the finite sets. Each outcome of positive mass has size at most n. The independent centered coordinates have a common finite variance.

For a random set of size at most n almost surely and independent centered coordinates of common variance v, average the products of 1 + ξ_i over the set law. The coefficients are inclusion probabilities. At degree k the second moment is v^k times the expected number of k-element subsets common to two independent sets.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Expansion for a random set of bounded size” shares an internal proof step with “Expanding weighted sums of products”. The public counterpart is outside the dependency count.

“Expansion for a random set of bounded size” shares an internal proof step with “A weighted intersection identity for inclusion coefficients”. The public counterpart is outside the dependency count.

“Expansion for a random set of bounded size” uses “Polynomial chaos in mean square”.

## All indexed dependencies (2)

### Named in the type

- [Definition 18.1 · Polynomial chaos in mean square](../results/DirectedPolymer.HasPolynomialChaos.md) · definition · `DirectedPolymer.HasPolynomialChaos` · [map](DirectedPolymer.HasPolynomialChaos.md)

### Through terms in the type

- [Definition 18.4 · Monomial indexed by a finite set](../results/DirectedPolymer.chaosMonomial.md) · definition · `DirectedPolymer.chaosMonomial` · [map](DirectedPolymer.chaosMonomial.md)

## Used by (2)

### Polynomial chaos and the polymer expansion

- [Theorem 18.3 · Second moment at a fixed degree of the polymer expansion](../results/DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment` · [map](DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md)
- [Theorem 18.2 · Polynomial chaos expansion of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.md) · theorem · `DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos` · [map](DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.md)

## Common internal steps outside the counts

- [Theorem 18.9 · Uniqueness of coefficients for monomials with positive second moment](../results/DirectedPolymer.HasPolynomialChaos.ae_eq_iff.md) · theorem · `DirectedPolymer.HasPolynomialChaos.ae_eq_iff` · [map](DirectedPolymer.HasPolynomialChaos.ae_eq_iff.md)
- [Theorem 18.13 · Decomposition into homogeneous components](../results/DirectedPolymer.HasPolynomialChaos.exists_homogeneous.md) · theorem · `DirectedPolymer.HasPolynomialChaos.exists_homogeneous` · [map](DirectedPolymer.HasPolynomialChaos.exists_homogeneous.md)
- [Theorem 18.7 · Mean and second moment from the coefficients](../results/DirectedPolymer.HasPolynomialChaos.moments.md) · theorem · `DirectedPolymer.HasPolynomialChaos.moments` · [map](DirectedPolymer.HasPolynomialChaos.moments.md)
- [Theorem 18.15 · Expansion of weighted sums of products](../results/DirectedPolymer.hasPolynomialChaos_sum_prod_one_add.md) · theorem · `DirectedPolymer.hasPolynomialChaos_sum_prod_one_add` · [map](DirectedPolymer.hasPolynomialChaos_sum_prod_one_add.md)
- [Theorem 18.16 · Weighted intersection identity for inclusion coefficients](../results/DirectedPolymer.sum_inclusion_mul_eq_sum_inter.md) · theorem · `DirectedPolymer.sum_inclusion_mul_eq_sum_inter` · [map](DirectedPolymer.sum_inclusion_mul_eq_sum_inter.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
