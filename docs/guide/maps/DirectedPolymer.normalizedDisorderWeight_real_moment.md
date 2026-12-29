# Theorem 15.1 · Real moments of a normalized site weight — dependency map

[Interactive map](DirectedPolymer.normalizedDisorderWeight_real_moment.html) · [Dependency data](DirectedPolymer.normalizedDisorderWeight_real_moment.json) · [Theorem 15.1 · Real moments of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_real_moment.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.DisorderMoments.M13_1
#check DirectedPolymer.normalizedDisorderWeight_real_moment
```

One import loads the prerequisites. Use a probability law on the real line and the exponential integrability specified for each parameter.

For real h the moment of Y of order h is finite exactly when the exponential moment of the disorder at hβ is finite. In that case it equals this exponential moment divided by the h-th power of the exponential moment at β. For positive h the same finiteness condition characterizes the absolute moment of Y − 1 of order h.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Real moments of one normalized weight” uses “A normalized site weight”.

## All indexed dependencies (1)

### Named in the type

- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 15.6 · Site weight variance as inverse temperature tends to zero](../results/DirectedPolymer.normalizedDisorderWeightVariance_tendsto_div_sq.md) · theorem · `DirectedPolymer.normalizedDisorderWeightVariance_tendsto_div_sq` · [map](DirectedPolymer.normalizedDisorderWeightVariance_tendsto_div_sq.md)
- [Theorem 15.5 · Right derivative of the normalized weight at zero](../results/DirectedPolymer.normalizedDisorderWeight_sub_one_tendsto_Lp.md) · theorem · `DirectedPolymer.normalizedDisorderWeight_sub_one_tendsto_Lp` · [map](DirectedPolymer.normalizedDisorderWeight_sub_one_tendsto_Lp.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
