# Theorem 18.10 · Approximation by finite sets of coordinates — dependency map

[Interactive map](DirectedPolymer.HasPolynomialChaos.tendsto_powerset.html) · [Dependency data](DirectedPolymer.HasPolynomialChaos.tendsto_powerset.json) · [Theorem 18.10 · Approximation by finite sets of coordinates](../results/DirectedPolymer.HasPolynomialChaos.tendsto_powerset.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.PolynomialChaos.PC1_6
#check DirectedPolymer.HasPolynomialChaos.tendsto_powerset
```

One import loads the prerequisites. Assume a polynomial chaos expansion in mean square. Each coordinate must belong to every sufficiently late finite set in the sequence.

Take finite sets of coordinates that eventually contain each given coordinate. The sums over all subsets of these sets converge in mean square to the expanded variable.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Approximation by finite sets of coordinates” uses “Polynomial chaos in mean square”.

“Polynomial chaos in mean square” uses “The monomial associated with a finite set”.

## All indexed dependencies (2)

### Named in the type

- [Definition 18.1 · Polynomial chaos in mean square](../results/DirectedPolymer.HasPolynomialChaos.md) · definition · `DirectedPolymer.HasPolynomialChaos` · [map](DirectedPolymer.HasPolynomialChaos.md)
- [Definition 18.4 · Monomial indexed by a finite set](../results/DirectedPolymer.chaosMonomial.md) · definition · `DirectedPolymer.chaosMonomial` · [map](DirectedPolymer.chaosMonomial.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
