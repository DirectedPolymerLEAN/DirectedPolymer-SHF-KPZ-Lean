module

public import DirectedPolymer.CriticalInverseTemperature
public import DirectedPolymer.Frozen.FreeEnergyLimits.Characterization
public import DirectedPolymer.Frozen.ReferenceWalkEstimates.CollisionGreenFiniteness
public import DirectedPolymer.SharpSecondMoments
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Topology.UniformSpace.UniformConvergence

public import DirectedPolymer.FreeEnergyAndL2.Definition

public import DirectedPolymer.FreeEnergyAndL2.Providers.Support.EnergyConvex
public import DirectedPolymer.FreeEnergyAndL2.Providers.Support.EnergyCanonical
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.FreeEnergyAndL2.Providers
@[expose] public section


theorem freeEnergy_convex : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (β₁ β₂ : ℝ)
  (hExp₁ : Integrable (fun r : ℝ => Real.exp (β₁ * r)) ν)
  (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν)
  (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
  let t := a * β₁ + b * β₂
  let e : Integrable (fun r : ℝ => Real.exp (t * r)) ν :=
    convex_integrableExpSet (X := id) (μ := ν) (x := β₁) (y := β₂)
      hExp₁ hExp₂ ha hb hab
  let F := fun (β : ℝ) (eβ : Integrable (fun r : ℝ => Real.exp (β * r)) ν) =>
    normalizedFreeEnergy p ν β eβ hAbs
  F t e + cgf id ν t ≤
    a * (F β₁ hExp₁ + cgf id ν β₁) + b * (F β₂ hExp₂ + cgf id ν β₂)
) := by
  intro d p ν _ hAbs s t es et a b ha hb hab r er F
  let P := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
  let ω := fun j (η : ℕ+ × LatticeSite d → ℝ) => η j
  obtain ⟨hLaw, hIndep⟩ := canonicalEnergyLaw d ν
  have hlim (v : ℝ) (ev : Integrable (fun z : ℝ => Real.exp (v * z)) ν) :=
    ((normalizedFreeEnergy_characterization p ν v ev hAbs P ω hLaw hIndep).1 0).add
      (tendsto_const_nhds (x := cgf id ν v))
  apply le_of_tendsto_of_tendsto (hlim r er)
    (((hlim s es).const_mul a).add ((hlim t et).const_mul b))
  exact Eventually.of_forall fun N =>
    originalFiniteConvex p ν hAbs P ω hLaw hIndep 0 N s t es et a b ha hb hab

end
end DirectedPolymer.Internal.FreeEnergyAndL2.Providers
