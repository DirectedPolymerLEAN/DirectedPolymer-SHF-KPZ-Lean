-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Weighted sums, first crossings and weak disorder. Approved 19 December 2026, B1. -/
module

public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Moments.IntegrableExpMul

public import DirectedPolymer.StoppedMoments.FirstCrossingTime
public import DirectedPolymer.StoppedMoments.ValueAtFirstCrossing

import DirectedPolymer.StoppedMoments.Providers.B1
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FreeEnergyAndL2
public import DirectedPolymer.PolymerComparisons.ConvexOrder
public import DirectedPolymer.PolymerComparisons.NormalizedPointToPlanePartitionFunctionLaw
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal BigOperators Topology
universe u v
namespace DirectedPolymer
@[expose] public section


theorem firstCrossingTime_and_valueAtFirstCrossing : (
∀ {Ω : Type u} (W : ℕ → Ω → ℝ≥0∞) (A : ℝ≥0∞) (ζ : Ω),
  let τ := firstCrossingTime W A
  let H := valueAtFirstCrossing W A
  (∀ n : ℕ, τ ζ = (n : WithTop ℕ) ↔
    1 ≤ n ∧ A ≤ W n ζ ∧ ∀ k : ℕ, 1 ≤ k → k < n → W k ζ < A) ∧
  (τ ζ = ⊤ ↔ ∀ n : ℕ, 1 ≤ n → W n ζ < A) ∧
  (τ ζ = ⊤ → H ζ = 0) ∧
  (∀ n : ℕ, τ ζ = (n : WithTop ℕ) → H ζ = W n ζ)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.StoppedMoments.Providers.B1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
