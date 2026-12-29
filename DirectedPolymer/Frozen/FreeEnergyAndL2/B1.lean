-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Free energy and the second-moment threshold. Approved 17 December 2026, B1. -/
module

public import DirectedPolymer.CriticalInverseTemperature
public import DirectedPolymer.Frozen.FreeEnergyLimits.Characterization
public import DirectedPolymer.Frozen.ReferenceWalkEstimates.CollisionGreenFiniteness
public import DirectedPolymer.SharpSecondMoments
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Topology.UniformSpace.UniformConvergence

public import DirectedPolymer.FreeEnergyAndL2.Definition

import DirectedPolymer.FreeEnergyAndL2.Providers.B1

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section


theorem normalizedDisorderWeightVariance_mono_and_strictMono_of_finite : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β₁ β₂ : ℝ) (h₁ : 0 ≤ β₁) (h₁₂ : β₁ ≤ β₂)
  (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν),
  let hExp₁ := integrable_exp_mul_of_nonneg_of_le (X := id) hExp₂ h₁ h₁₂
  let v₁ := normalizedDisorderWeightVariance ν β₁ hExp₁
  let v₂ := normalizedDisorderWeightVariance ν β₂ hExp₂
  v₁ ≤ v₂ ∧
  ((¬ ∃ c : ℝ, ∀ᵐ r ∂ν, r = c) → β₁ < β₂ → v₁ ≠ ∞ → v₁ < v₂)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.FreeEnergyAndL2.Providers.normalizedDisorderWeightVariance_mono_and_strictMono_of_finite
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
