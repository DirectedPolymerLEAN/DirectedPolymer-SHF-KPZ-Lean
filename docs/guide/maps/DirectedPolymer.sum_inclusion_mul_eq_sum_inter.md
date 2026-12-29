# Theorem 18.16 · Weighted intersection identity for inclusion coefficients — dependency map

[Interactive map](DirectedPolymer.sum_inclusion_mul_eq_sum_inter.html) · [Dependency data](DirectedPolymer.sum_inclusion_mul_eq_sum_inter.json) · [Theorem 18.16 · Weighted intersection identity for inclusion coefficients](../results/DirectedPolymer.sum_inclusion_mul_eq_sum_inter.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC3_2
#check DirectedPolymer.sum_inclusion_mul_eq_sum_inter
```

One import loads the prerequisites. Take two deterministic families of finite sets with real weights and a real number r_i for each coordinate. In each family, multiply the absolute weight of a set by the product of √(1 + |r_i|) over its elements. Require the resulting terms to be summable.

For two weighted families of sets, sum the products of their inclusion coefficients at A times the product of r_i over A. This equals the sum over pairs of sets of their weights times the product of 1 + r_i on the intersection. The corresponding identity holds at each degree.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Second moment at a fixed degree of the polymer expansion” uses “A weighted intersection identity for inclusion coefficients”.

## All indexed dependencies (0)

No earlier indexed library dependency.

## Used by (1)

### Polynomial chaos and the polymer expansion

- [Theorem 18.3 · Second moment at a fixed degree of the polymer expansion](../results/DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment` · [map](DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md)

## Common internal steps outside the counts

- [Theorem 18.17 · Expansion for a random set of bounded size](../results/DirectedPolymer.randomSet_partitionFunction_chaos.md) · theorem · `DirectedPolymer.randomSet_partitionFunction_chaos` · [map](DirectedPolymer.randomSet_partitionFunction_chaos.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
