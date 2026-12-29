module

public import DirectedPolymer.CriticalInverseTemperature
public import DirectedPolymer.Frozen.FreeEnergyLimits.Characterization
public import DirectedPolymer.Frozen.ReferenceWalkEstimates.CollisionGreenFiniteness
public import DirectedPolymer.SharpSecondMoments
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Topology.UniformSpace.UniformConvergence

public import DirectedPolymer.FreeEnergyAndL2.Definition

public import DirectedPolymer.FreeEnergyAndL2.Providers.Support.ThresholdEndpoint
import Mathlib.Tactic

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.FreeEnergyAndL2.Providers
@[expose] public section


theorem l2CriticalInverseTemperature_endpoint : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hβ : 0 ≤ β) (hc : ENNReal.ofReal β = l2CriticalInverseTemperature p ν),
  Integrable (fun r : ℝ => Real.exp (2 * β * r)) ν ∧
  ∃ hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν,
    let ρ := normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p
    ρ ≤ 1 ∧
    (0 < β → (∃ a : ℝ, 2 * β < a ∧ Integrable (fun r : ℝ => Real.exp (a * r)) ν) →
      ρ = 1)
) := by
  intro d p ν _ β hβ hc
  rcases hβ.eq_or_lt with heq | hb
  · subst β
    refine ⟨by simp, by simp, ?_⟩
    simp [variance_at_zero]
  have hn : ¬ ∃ c : ℝ, ∀ᵐ r ∂ν, r = c := by
    intro h
    obtain ⟨e, hz⟩ := constant_weight_variance ν h (β + 1)
    have hg := above_threshold p ν (β + 1) e (by
      rw [← hc]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
    simp [hz] at hg
  have hp : 0 < l2CriticalInverseTemperature p ν := hc ▸ ENNReal.ofReal_pos.mpr hb
  have hf := ((threshold_pos_iff p ν hn).mp hp).1
  obtain ⟨e₂,e,hle⟩ := endpoint_of_variance_bound ν β hb
    (referenceWalkCollisionGreenFunction p) (referenceWalkCollisionGreenFunction_pos p) hf
    (fun t ht htb => below_threshold p ν t ht (hc ▸ (ENNReal.ofReal_lt_ofReal_iff hb).mpr htb))
  refine ⟨e₂,e,hle,?_⟩
  rintro _ ⟨a, ha, ea⟩
  exact endpoint_product_eq_one p ν β hb hc e hf hle a ha ea

end
end DirectedPolymer.Internal.FreeEnergyAndL2.Providers
