# Theorem 5.40 · Monotonicity of the variance of a normalized weight — dependency map

[Interactive map](DirectedPolymer.normalizedDisorderWeightVariance_mono_and_strictMono_of_finite.html) · [Dependency data](DirectedPolymer.normalizedDisorderWeightVariance_mono_and_strictMono_of_finite.json) · [Theorem 5.40 · Monotonicity of the variance of a normalized weight](../results/DirectedPolymer.normalizedDisorderWeightVariance_mono_and_strictMono_of_finite.md)

## Using the theorem

```lean
import DirectedPolymer.FreeEnergyAndL2
#check DirectedPolymer.normalizedDisorderWeightVariance_mono_and_strictMono_of_finite
```

One import loads the prerequisites. The variance σ(β)² may be infinite. The second-moment and weak-disorder thresholds β₂ and β_(c) refer to nonnegative inverse temperatures. G counts meetings after time zero.

For 0 ≤ a ≤ b with b admissible, σ(a)² ≤ σ(b)², allowing infinity. For nonconstant disorder the inequality is strict when a < b and σ(a)² is finite. The larger variance may be infinite.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“Monotonicity of the variance of a normalized weight” uses “When is the variance finite?”.

“When is the variance finite?” uses “Variance of a normalized weight”.

“When is the variance finite?” uses “Annealed free energy”.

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

- [Theorem 5.45 · Positivity criterion for the second-moment threshold](../results/DirectedPolymer.l2CriticalInverseTemperature_pos_iff.md) · theorem · `DirectedPolymer.l2CriticalInverseTemperature_pos_iff` · [map](DirectedPolymer.l2CriticalInverseTemperature_pos_iff.md)
- [Theorem 5.41 · Strict collision bound below the second-moment threshold](../results/DirectedPolymer.variance_mul_collisionGreenFunction_lt_one_of_lt_l2CriticalInverseTemperature.md) · theorem · `DirectedPolymer.variance_mul_collisionGreenFunction_lt_one_of_lt_l2CriticalInverseTemperature` · [map](DirectedPolymer.variance_mul_collisionGreenFunction_lt_one_of_lt_l2CriticalInverseTemperature.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
