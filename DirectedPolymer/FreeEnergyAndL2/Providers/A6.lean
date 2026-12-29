module

public import DirectedPolymer.CriticalInverseTemperature
public import DirectedPolymer.Frozen.FreeEnergyLimits.Characterization
public import DirectedPolymer.Frozen.ReferenceWalkEstimates.CollisionGreenFiniteness
public import DirectedPolymer.SharpSecondMoments
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Topology.UniformSpace.UniformConvergence

public import DirectedPolymer.FreeEnergyAndL2.Definition

public import DirectedPolymer.FreeEnergyAndL2.Providers.Support.EnergyUniform
public import DirectedPolymer.FreeEnergyAndL2.Providers.Support.EnergyEndpoint
public import DirectedPolymer.Frozen.TiltedBlocksAndDisorder.WeakDisorderZeroFreeEnergy
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.FreeEnergyAndL2.Providers
@[expose] public section


theorem normalizedFreeEnergy_eq_zero_of_le_criticalInverseTemperature : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (β : ℝ) (hβ : 0 ≤ β) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hle : ENNReal.ofReal β ≤ criticalInverseTemperature p ν),
  normalizedFreeEnergy p ν β hExp hAbs = 0
) := by
  intro d p ν _ hAbs β hβ eβ hle
  rcases hβ.eq_or_lt with hz | hp
  · subst β
    exact normalizedFreeEnergy_zero p ν hAbs
  let P := Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)
  let ω := fun j (η : ℕ+ × LatticeSite d → ℝ) => η j
  obtain ⟨hLaw, hIndep⟩ := canonicalEnergyLaw d ν
  let I := Set.Icc 0 β
  let e := fun t : I => integrable_exp_mul_of_nonneg_of_le
    (X := id) eβ t.property.1 t.property.2
  let F := fun t : I => normalizedFreeEnergy p ν t (e t) hAbs
  have hc : Continuous F :=
    (energyUniformConvergence p ν hAbs P ω hLaw hIndep 0 β hβ eβ).2.1
  -- Below β, strict subcriticality gives weak disorder. Only the expected free
  -- energy identity needs to be extended by continuity to the right endpoint.
  refine energyEndpointZero β hp F hc ?_
  intro t ht
  have hsub : ENNReal.ofReal (t : ℝ) < criticalInverseTemperature p ν :=
    ((ENNReal.ofReal_lt_ofReal_iff hp).mpr ht).trans_le hle
  obtain ⟨et, hw⟩ := weakDisorder_of_lt_criticalInverseTemperature p ν t t.property.1
    hsub P ω hIndep hLaw 0
  exact normalizedFreeEnergy_eq_zero_of_weakDisorder p ν t et hAbs P ω hLaw hIndep 0 hw

end
end DirectedPolymer.Internal.FreeEnergyAndL2.Providers
