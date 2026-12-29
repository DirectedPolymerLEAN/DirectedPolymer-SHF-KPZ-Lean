# Theorem 18.22 · Independence and moments of centered site weights — dependency map

[Interactive map](DirectedPolymer.normalizedDisorderWeight_sub_one_independent_moments.html) · [Dependency data](DirectedPolymer.normalizedDisorderWeight_sub_one_independent_moments.json) · [Theorem 18.22 · Independence and moments of centered site weights](../results/DirectedPolymer.normalizedDisorderWeight_sub_one_independent_moments.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.PolymerChaos.PC4_3
#check DirectedPolymer.normalizedDisorderWeight_sub_one_independent_moments
```

One import loads the prerequisites. Use independent copies of a disorder with admissible β and finite variance of the normalized weight.

With independent identically distributed disorder and finite normalized site variance, the centered weights ξ are independent, have mean zero and have second moment σ(β)².

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Independence and moments of centered site weights” uses “Variance of a normalized weight”.

“Independence and moments of centered site weights” uses “Annealed free energy”.

“Variance of a normalized weight” uses “A normalized site weight”.

## All indexed dependencies (3)

### Named in the type

- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)
- [Definition 4.7 · Variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeightVariance.md) · definition · `DirectedPolymer.normalizedDisorderWeightVariance` · [map](DirectedPolymer.normalizedDisorderWeightVariance.md)

### Additional ingredients in the proof

- [Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · definition · `DirectedPolymer.annealedFreeEnergy` · [map](DirectedPolymer.annealedFreeEnergy.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 18.3 · Second moment at a fixed degree of the polymer expansion](../results/DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md) · theorem · `DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment` · [map](DirectedPolymer.normalizedPointToPlane_chaos_order_second_moment.md)
- [Theorem 18.2 · Polynomial chaos expansion of the normalized partition function](../results/DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.md) · theorem · `DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos` · [map](DirectedPolymer.normalizedPointToPlane_hasPolynomialChaos.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
