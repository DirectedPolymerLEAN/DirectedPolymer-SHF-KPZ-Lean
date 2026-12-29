# Theorem 15.5 · Right derivative of the normalized weight at zero — dependency map

[Interactive map](DirectedPolymer.normalizedDisorderWeight_sub_one_tendsto_Lp.html) · [Dependency data](DirectedPolymer.normalizedDisorderWeight_sub_one_tendsto_Lp.json) · [Theorem 15.5 · Right derivative of the normalized weight at zero](../results/DirectedPolymer.normalizedDisorderWeight_sub_one_tendsto_Lp.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.DisorderMoments.M13_3
#check DirectedPolymer.normalizedDisorderWeight_sub_one_tendsto_Lp
```

One import loads the prerequisites. Fix a real number h ≥ 1. Require a finite moment of that order of the negative part of the disorder. Approach zero from above through admissible inverse temperatures.

As β decreases to zero, the difference quotient (Y − 1)/β tends almost surely and in mean of order h to the disorder minus its mean. The logarithm of the exponential moment divided by β tends to that mean.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Right derivative of the normalized weight at zero” uses “A normalized site weight”.

“Right derivative of the normalized weight at zero” shares an internal proof step with “Real moments of one normalized weight”. The public counterpart is outside the dependency count.

## All indexed dependencies (1)

### Named in the type

- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 15.1 · Real moments of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_real_moment.md) · theorem · `DirectedPolymer.normalizedDisorderWeight_real_moment` · [map](DirectedPolymer.normalizedDisorderWeight_real_moment.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
