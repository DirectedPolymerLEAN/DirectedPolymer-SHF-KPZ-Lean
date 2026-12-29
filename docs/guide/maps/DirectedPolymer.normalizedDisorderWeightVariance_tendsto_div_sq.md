# Theorem 15.6 · Site weight variance as inverse temperature tends to zero — dependency map

[Interactive map](DirectedPolymer.normalizedDisorderWeightVariance_tendsto_div_sq.html) · [Dependency data](DirectedPolymer.normalizedDisorderWeightVariance_tendsto_div_sq.json) · [Theorem 15.6 · Site weight variance as inverse temperature tends to zero](../results/DirectedPolymer.normalizedDisorderWeightVariance_tendsto_div_sq.md)

## Using the theorem

```lean
import DirectedPolymer.Frozen.DisorderMoments.M13_4
#check DirectedPolymer.normalizedDisorderWeightVariance_tendsto_div_sq
```

One import loads the prerequisites. Use a probability law on the real line and the exponential integrability specified for each parameter.

A positive inverse temperature is admissible if the exponential moment of the disorder at that parameter is finite. As admissible parameters approach zero from above, the variance of the normalized site weight, denoted by σ(β)², is eventually finite and tends to zero. The ratio σ(β)²/β² tends to the variance of the disorder if its second moment is finite and to infinity otherwise.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Variance of the normalized weight near inverse temperature zero” uses “When is the variance finite?”.

“Variance of the normalized weight near inverse temperature zero” shares an internal proof step with “Real moments of one normalized weight”. The public counterpart is outside the dependency count.

“When is the variance finite?” uses “Variance of a normalized weight”.

## All indexed dependencies (4)

### Named in the type

- [Definition 4.7 · Variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeightVariance.md) · definition · `DirectedPolymer.normalizedDisorderWeightVariance` · [map](DirectedPolymer.normalizedDisorderWeightVariance.md)

### Through terms in the type

- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)

### Additional ingredients in the proof

- [Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · definition · `DirectedPolymer.annealedFreeEnergy` · [map](DirectedPolymer.annealedFreeEnergy.md)
- [Theorem 4.9 · Finiteness of the variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance.md) · theorem · `DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance` · [map](DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 15.1 · Real moments of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_real_moment.md) · theorem · `DirectedPolymer.normalizedDisorderWeight_real_moment` · [map](DirectedPolymer.normalizedDisorderWeight_real_moment.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
