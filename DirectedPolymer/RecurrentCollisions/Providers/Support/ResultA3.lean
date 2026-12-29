module
public import DirectedPolymer.RecurrentCollisions.ReferenceWalkCollisionLocalTimeLaplaceTransform
public import DirectedPolymer.RecurrentCollisions.Providers.Support.ResultA2
public import DirectedPolymer.FreeEnergyAndL2.Providers.Support.ThresholdBasic
public import DirectedPolymer.CriticalInverseTemperature.Providers.Support.Phases
public import DirectedPolymer.FreeEnergyAndL2.Providers.Support.EnergyCanonical
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.RecurrentCollisions.Proofs
public section

theorem A3 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν],
  criticalInverseTemperature p ν = 0 ↔ l2CriticalInverseTemperature p ν = 0
) := by
  intro d p ν _
  constructor
  · intro hz
    exact bot_unique ((l2CriticalInverseTemperature_le_criticalInverseTemperature p ν).trans hz.le)
  · intro hz
    have hn : ¬ ∃ c : ℝ, ∀ᵐ r ∂ν, r = c := by
      intro hc
      obtain ⟨e,he⟩ := FreeEnergyAndL2.constant_weight_variance ν hc 1
      have h : ENNReal.ofReal 1 ≤ l2CriticalInverseTemperature p ν := by
        apply le_sSup
        refine ⟨⟨1,zero_le_one⟩, e, ENNReal.ofReal_eq_coe_nnreal zero_le_one, ?_⟩
        change normalizedDisorderWeightVariance ν 1 e * referenceWalkCollisionGreenFunction p ≤ 1
        rw [he,zero_mul]
        exact zero_le_one
      simp [hz] at h
    apply bot_unique
    apply sSup_le
    rintro b ⟨t,e,rfl,hw⟩
    by_cases ht : t = 0
    · simp [ht]
    have hp : 0 < (t : ℝ) := by exact_mod_cast (pos_of_ne_zero ht)
    have hg : referenceWalkCollisionGreenFunction p = ∞ := by
      by_contra h
      have h2 := (l2CriticalInverseTemperature_pos_iff p ν hn).mpr
        ⟨lt_top_iff_ne_top.mpr h,t,hp,e⟩
      exact h2.ne hz.symm
    obtain ⟨hl,hi⟩ := FreeEnergyAndL2.canonicalEnergyLaw d ν
    exact ((CriticalInverseTemperature.weak_iff_not_strong p ν t e _ _ hi hl 0).mp hw
      (A2 p ν t e _ _ hi hl hn hp.ne' hg 0)).elim

end
end DirectedPolymer.Internal.RecurrentCollisions.Proofs
