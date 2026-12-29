module

public import DirectedPolymer.CriticalInverseTemperature
public import DirectedPolymer.Frozen.FreeEnergyLimits.Characterization
public import DirectedPolymer.Frozen.ReferenceWalkEstimates.CollisionGreenFiniteness
public import DirectedPolymer.SharpSecondMoments
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Topology.UniformSpace.UniformConvergence

public import DirectedPolymer.FreeEnergyAndL2.Definition

public import DirectedPolymer.FreeEnergyAndL2.Providers.Support.VarianceOrder
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.FreeEnergyAndL2.Providers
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
) := by
  exact variance_order

end
end DirectedPolymer.Internal.FreeEnergyAndL2.Providers
