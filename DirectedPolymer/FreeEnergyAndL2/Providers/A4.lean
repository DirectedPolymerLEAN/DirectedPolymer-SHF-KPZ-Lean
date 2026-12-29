module

public import DirectedPolymer.CriticalInverseTemperature
public import DirectedPolymer.Frozen.FreeEnergyLimits.Characterization
public import DirectedPolymer.Frozen.ReferenceWalkEstimates.CollisionGreenFiniteness
public import DirectedPolymer.SharpSecondMoments
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Topology.UniformSpace.UniformConvergence

public import DirectedPolymer.FreeEnergyAndL2.Definition

public import DirectedPolymer.FreeEnergyAndL2.Providers.Support.EnergyFiniteVariation
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.FreeEnergyAndL2.Providers
@[expose] public section


theorem normalizedFreeEnergy_sub_bounds : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (β₁ β₂ : ℝ) (h₁ : 0 ≤ β₁) (h₁₂ : β₁ ≤ β₂)
  (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν),
  let hExp₁ := integrable_exp_mul_of_nonneg_of_le (X := id) hExp₂ h₁ h₁₂
  let F := fun (β : ℝ) (eβ : Integrable (fun r : ℝ => Real.exp (β * r)) ν) =>
    normalizedFreeEnergy p ν β eβ hAbs
  0 ≤ F β₁ hExp₁ - F β₂ hExp₂ ∧
  F β₁ hExp₁ - F β₂ hExp₂ ≤
    cgf id ν β₂ - cgf id ν β₁ - (β₂ - β₁) * (∫ r : ℝ, r ∂ν)
) := by
  intro d p ν _ hAbs s t hs hst et es F
  let P := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
  let ω := fun j (η : ℕ+ × LatticeSite d → ℝ) => η j
  obtain ⟨hLaw, hIndep⟩ := canonicalEnergyLaw d ν
  have hlim := ((normalizedFreeEnergy_characterization p ν s es hAbs P ω hLaw hIndep).1 0).sub
    ((normalizedFreeEnergy_characterization p ν t et hAbs P ω hLaw hIndep).1 0)
  have h (N : ℕ+) := finiteVariation p ν hAbs P ω hLaw hIndep 0 N s t hs hst et
  exact ⟨ge_of_tendsto hlim (Eventually.of_forall fun N => (h N).1),
    le_of_tendsto hlim (Eventually.of_forall fun N => (h N).2)⟩

end
end DirectedPolymer.Internal.FreeEnergyAndL2.Providers
