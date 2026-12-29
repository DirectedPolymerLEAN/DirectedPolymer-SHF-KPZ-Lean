# Theorem 18.11 · Projection onto a family of monomials — dependency map

[Interactive map](DirectedPolymer.HasPolynomialChaos.restrict.html) · [Dependency data](DirectedPolymer.HasPolynomialChaos.restrict.json) · [Theorem 18.11 · Projection onto a family of monomials](../results/DirectedPolymer.HasPolynomialChaos.restrict.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC2_1
#check DirectedPolymer.HasPolynomialChaos.restrict
```

One import loads the prerequisites. For the orthogonal expansion use centered, square-integrable coordinates, independent across sites. Paired fields can be dependent at the same site.

Retain any family of finite index sets. The retained expansion and the remainder are orthogonal. The mean squared error equals the sum of the second-moment contributions of the omitted sets.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Projection onto a family of monomials” shares an internal proof step with “Orthogonality of monomials on different sets”. The public counterpart is outside the dependency count.

“Projection onto a family of monomials” shares an internal proof step with “Mean and second moment from the coefficients”. The public counterpart is outside the dependency count.

“Projection onto a family of monomials” uses “Polynomial chaos in mean square”.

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

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
