# Theorem 18.9 · Uniqueness of coefficients for monomials with positive second moment — dependency map

[Interactive map](DirectedPolymer.HasPolynomialChaos.ae_eq_iff.html) · [Dependency data](DirectedPolymer.HasPolynomialChaos.ae_eq_iff.json) · [Theorem 18.9 · Uniqueness of coefficients for monomials with positive second moment](../results/DirectedPolymer.HasPolynomialChaos.ae_eq_iff.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC1_5
#check DirectedPolymer.HasPolynomialChaos.ae_eq_iff
```

One import loads the prerequisites. For the orthogonal expansion use centered, square-integrable coordinates, independent across sites. Paired fields can be dependent at the same site.

Two expansions in the same independent centered field agree almost surely exactly when their coefficients agree on every set with strictly positive variance product.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Uniqueness of coefficients for monomials with positive second moment” uses “Polynomial chaos in mean square”.

“Uniqueness of coefficients for monomials with positive second moment” shares an internal proof step with “Mean and second moment from the coefficients”. The public counterpart is outside the dependency count.

“Polynomial chaos in mean square” uses “The monomial associated with a finite set”.

## All indexed dependencies (2)

### Named in the type

- [Definition 18.1 · Polynomial chaos in mean square](../results/DirectedPolymer.HasPolynomialChaos.md) · definition · `DirectedPolymer.HasPolynomialChaos` · [map](DirectedPolymer.HasPolynomialChaos.md)

### Through terms in the type

- [Definition 18.4 · Monomial indexed by a finite set](../results/DirectedPolymer.chaosMonomial.md) · definition · `DirectedPolymer.chaosMonomial` · [map](DirectedPolymer.chaosMonomial.md)

## Used by (1)

### Polynomial chaos and the polymer expansion

- [Theorem 18.3 · Second moment at a fixed degree of the polymer expansion](../results/DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment` · [map](DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md)

## Common internal steps outside the counts

- [Theorem 18.13 · Decomposition into homogeneous components](../results/DirectedPolymer.HasPolynomialChaos.exists_homogeneous.md) · theorem · `DirectedPolymer.HasPolynomialChaos.exists_homogeneous` · [map](DirectedPolymer.HasPolynomialChaos.exists_homogeneous.md)
- [Theorem 18.7 · Mean and second moment from the coefficients](../results/DirectedPolymer.HasPolynomialChaos.moments.md) · theorem · `DirectedPolymer.HasPolynomialChaos.moments` · [map](DirectedPolymer.HasPolynomialChaos.moments.md)
- [Theorem 18.17 · Expansion for a random set of bounded size](../results/DirectedPolymer.randomSet_partitionFunction_chaos.md) · theorem · `DirectedPolymer.randomSet_partitionFunction_chaos` · [map](DirectedPolymer.randomSet_partitionFunction_chaos.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
