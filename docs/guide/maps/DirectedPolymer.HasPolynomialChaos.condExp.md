# Theorem 18.12 · Conditional expectation given selected coordinates — dependency map

[Interactive map](DirectedPolymer.HasPolynomialChaos.condExp.html) · [Dependency data](DirectedPolymer.HasPolynomialChaos.condExp.json) · [Theorem 18.12 · Conditional expectation given selected coordinates](../results/DirectedPolymer.HasPolynomialChaos.condExp.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC2_2
#check DirectedPolymer.HasPolynomialChaos.condExp
```

One import loads the prerequisites. For the orthogonal expansion use centered, square-integrable coordinates, independent across sites. Paired fields can be dependent at the same site.

Suppose each centered coordinate is measurable with respect to its own σ-algebra and these σ-algebras are independent. Conditioning on those indexed by J retains precisely the terms supported in J. The omitted contributions sum to the mean squared error.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Conditional expectation given selected coordinates” uses “Polynomial chaos in mean square”.

“Conditional expectation given selected coordinates” shares an internal proof step with “Mean and second moment from the coefficients”. The public counterpart is outside the dependency count.

“Polynomial chaos in mean square” uses “The monomial associated with a finite set”.

## All indexed dependencies (2)

### Named in the type

- [Definition 18.1 · Polynomial chaos in mean square](../results/DirectedPolymer.HasPolynomialChaos.md) · definition · `DirectedPolymer.HasPolynomialChaos` · [map](DirectedPolymer.HasPolynomialChaos.md)

### Through terms in the type

- [Definition 18.4 · Monomial indexed by a finite set](../results/DirectedPolymer.chaosMonomial.md) · definition · `DirectedPolymer.chaosMonomial` · [map](DirectedPolymer.chaosMonomial.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 18.7 · Mean and second moment from the coefficients](../results/DirectedPolymer.HasPolynomialChaos.moments.md) · theorem · `DirectedPolymer.HasPolynomialChaos.moments` · [map](DirectedPolymer.HasPolynomialChaos.moments.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
