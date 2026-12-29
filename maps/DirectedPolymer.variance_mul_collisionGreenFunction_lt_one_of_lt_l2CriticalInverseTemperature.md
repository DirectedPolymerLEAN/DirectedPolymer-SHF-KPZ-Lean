# Theorem 5.41 · Strict collision bound below the second-moment threshold — dependency map

[Interactive map](DirectedPolymer.variance_mul_collisionGreenFunction_lt_one_of_lt_l2CriticalInverseTemperature.html) · [Dependency data](DirectedPolymer.variance_mul_collisionGreenFunction_lt_one_of_lt_l2CriticalInverseTemperature.json) · [Theorem 5.41 · Strict collision bound below the second-moment threshold](../results/DirectedPolymer.variance_mul_collisionGreenFunction_lt_one_of_lt_l2CriticalInverseTemperature.md)

## Using the theorem

```lean
import DirectedPolymer.FreeEnergyAndL2
#check DirectedPolymer.variance_mul_collisionGreenFunction_lt_one_of_lt_l2CriticalInverseTemperature
```

One import loads the prerequisites. The variance σ(β)² may be infinite. The second-moment and weak-disorder thresholds β₂ and β_(c) refer to nonnegative inverse temperatures. G counts meetings after time zero.

For each 0 ≤ β < β₂ the exponential moment at β is finite and σ(β)² G < 1.

See the full entry for notation, qualifications and all hypotheses.

## Diagram in words

“The strict product bound below the second-moment threshold” shares an internal proof step with “Monotonicity of the variance of a normalized weight”. The public counterpart is outside the dependency count.

“The strict product bound below the second-moment threshold” uses “The second-moment critical inverse temperature”.

“The strict product bound below the second-moment threshold” uses “When is the variance finite?”.

“The second-moment critical inverse temperature” uses “Expected number of meetings at positive times”.

“When is the variance finite?” uses “Variance of a normalized weight”.

## All indexed dependencies (14)

### Named in the type

- [Definition 4.6 · Collision Green function](../results/DirectedPolymer.referenceWalkCollisionGreenFunction.md) · definition · `DirectedPolymer.referenceWalkCollisionGreenFunction` · [map](DirectedPolymer.referenceWalkCollisionGreenFunction.md)
- [Abbreviation 1.4 · Site in the integer lattice](../results/DirectedPolymer.LatticeSite.md) · abbreviation · `DirectedPolymer.LatticeSite` · [map](DirectedPolymer.LatticeSite.md)
- [Definition 5.34 · Critical inverse temperature for bounded second moments](../results/DirectedPolymer.l2CriticalInverseTemperature.md) · definition · `DirectedPolymer.l2CriticalInverseTemperature` · [map](DirectedPolymer.l2CriticalInverseTemperature.md)
- [Definition 4.7 · Variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeightVariance.md) · definition · `DirectedPolymer.normalizedDisorderWeightVariance` · [map](DirectedPolymer.normalizedDisorderWeightVariance.md)

### Through terms in the type

- [Abbreviation 1.5 · Finite sequence of walk increments](../results/DirectedPolymer.PathIncrements.md) · abbreviation · `DirectedPolymer.PathIncrements` · [map](DirectedPolymer.PathIncrements.md)
- [Definition 1.53 · Normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight.md) · definition · `DirectedPolymer.normalizedDisorderWeight` · [map](DirectedPolymer.normalizedDisorderWeight.md)
- [Definition 4.5 · Meeting probability at a fixed time](../results/DirectedPolymer.referenceWalkCollisionProbability.md) · definition · `DirectedPolymer.referenceWalkCollisionProbability` · [map](DirectedPolymer.referenceWalkCollisionProbability.md)
- [Definition 1.6 · Walk position at a given time](../results/DirectedPolymer.pathPosition.md) · definition · `DirectedPolymer.pathPosition` · [map](DirectedPolymer.pathPosition.md)
- [Definition 1.7 · Reference probability of an increment sequence](../results/DirectedPolymer.referencePathProbability.md) · definition · `DirectedPolymer.referencePathProbability` · [map](DirectedPolymer.referencePathProbability.md)

### Additional ingredients in the proof

- [Definition 1.52 · Annealed free energy](../results/DirectedPolymer.annealedFreeEnergy.md) · definition · `DirectedPolymer.annealedFreeEnergy` · [map](DirectedPolymer.annealedFreeEnergy.md)
- [Theorem 4.8 · Meeting probability from transition probabilities](../results/DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq.md) · theorem · `DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq` · [map](DirectedPolymer.referenceWalkCollisionProbability_eq_tsum_transitionProbability_sq.md)
- [Theorem 2.10 · Positivity of the collision sum](../results/DirectedPolymer.referenceWalkCollisionGreenFunction_pos.md) · theorem · `DirectedPolymer.referenceWalkCollisionGreenFunction_pos` · [map](DirectedPolymer.referenceWalkCollisionGreenFunction_pos.md)
- [Definition 1.56 · Transition probability of the reference walk](../results/DirectedPolymer.referenceWalkTransitionProbability.md) · definition · `DirectedPolymer.referenceWalkTransitionProbability` · [map](DirectedPolymer.referenceWalkTransitionProbability.md)
- [Theorem 4.9 · Finiteness of the variance of a normalized site weight](../results/DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance.md) · theorem · `DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance` · [map](DirectedPolymer.normalizedDisorderWeight_second_moment_and_variance.md)

## Used by (0)

No other indexed library entry reaches this theorem.

## Common internal steps outside the counts

- [Theorem 5.3 · Collision bound at the second-moment threshold](../results/DirectedPolymer.l2CriticalInverseTemperature_endpoint.md) · theorem · `DirectedPolymer.l2CriticalInverseTemperature_endpoint` · [map](DirectedPolymer.l2CriticalInverseTemperature_endpoint.md)
- [Theorem 5.43 · Second-moment threshold via uniform moment bounds](../results/DirectedPolymer.l2CriticalInverseTemperature_eq_sSup_of_bounded_second_moments.md) · theorem · `DirectedPolymer.l2CriticalInverseTemperature_eq_sSup_of_bounded_second_moments` · [map](DirectedPolymer.l2CriticalInverseTemperature_eq_sSup_of_bounded_second_moments.md)
- [Theorem 5.44 · The second-moment threshold is at most the weak-disorder threshold](../results/DirectedPolymer.l2CriticalInverseTemperature_le_criticalInverseTemperature.md) · theorem · `DirectedPolymer.l2CriticalInverseTemperature_le_criticalInverseTemperature` · [map](DirectedPolymer.l2CriticalInverseTemperature_le_criticalInverseTemperature.md)
- [Theorem 5.45 · Positivity criterion for the second-moment threshold](../results/DirectedPolymer.l2CriticalInverseTemperature_pos_iff.md) · theorem · `DirectedPolymer.l2CriticalInverseTemperature_pos_iff` · [map](DirectedPolymer.l2CriticalInverseTemperature_pos_iff.md)
- [Theorem 5.40 · Monotonicity of the variance of a normalized weight](../results/DirectedPolymer.normalizedDisorderWeightVariance_mono_and_strictMono_of_finite.md) · theorem · `DirectedPolymer.normalizedDisorderWeightVariance_mono_and_strictMono_of_finite` · [map](DirectedPolymer.normalizedDisorderWeightVariance_mono_and_strictMono_of_finite.md)

## Scope

These paths describe the saved formalization. They may pass through internal lemmas. They do not establish mathematical necessity. Counts cover 518 indexed library entries and exclude Mathlib and the paper companion. See the JSON record for exact traces and the linked entries for their conditions.
