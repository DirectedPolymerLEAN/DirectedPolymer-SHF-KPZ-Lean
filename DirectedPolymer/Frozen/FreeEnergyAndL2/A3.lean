-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Free energy and the second-moment threshold. Approved 17 December 2026, A3. -/
module

public import DirectedPolymer.CriticalInverseTemperature
public import DirectedPolymer.Frozen.FreeEnergyLimits.Characterization
public import DirectedPolymer.Frozen.ReferenceWalkEstimates.CollisionGreenFiniteness
public import DirectedPolymer.SharpSecondMoments
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Topology.UniformSpace.UniformConvergence

public import DirectedPolymer.FreeEnergyAndL2.Definition

import DirectedPolymer.FreeEnergyAndL2.Providers.A3

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section


theorem normalizedFiniteFreeEnergy_sub_bounds : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (hIndep : iIndepFun ω P)
  (x : LatticeSite d) (N : ℕ+)
  (β₁ β₂ : ℝ) (h₁ : 0 ≤ β₁) (h₁₂ : β₁ ≤ β₂)
  (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν),
  let hExp₁ := integrable_exp_mul_of_nonneg_of_le (X := id) hExp₂ h₁ h₁₂
  let F := fun (β : ℝ) (eβ : Integrable (fun r : ℝ => Real.exp (β * r)) ν) =>
    normalizedFiniteFreeEnergy p ν β eβ hAbs P ω hLaw hIndep x N
  0 ≤ F β₁ hExp₁ - F β₂ hExp₂ ∧
  F β₁ hExp₁ - F β₂ hExp₂ ≤
    cgf id ν β₂ - cgf id ν β₁ - (β₂ - β₁) * (∫ r : ℝ, r ∂ν)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.FreeEnergyAndL2.Providers.normalizedFiniteFreeEnergy_sub_bounds
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
