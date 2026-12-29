module
public import DirectedPolymer.RecurrentCollisions.ReferenceWalkCollisionLocalTimeLaplaceTransform
public import DirectedPolymer.RecurrentCollisions.Providers.Support.ResultA3
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.RecurrentCollisions.Proofs
public section

theorem A4 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (_hν : ¬ ∃ c : ℝ, ∀ᵐ r ∂ν, r = c)
  (a : ℝ) (_ha : 0 < a) (_hExpA : Integrable (fun r : ℝ => Real.exp (a * r)) ν),
  (l2CriticalInverseTemperature p ν = 0 ↔ referenceWalkCollisionGreenFunction p = ∞) ∧
  (criticalInverseTemperature p ν = 0 ↔ referenceWalkCollisionGreenFunction p = ∞)
) := by
  intro d p ν _ hn a ha e
  have h : l2CriticalInverseTemperature p ν = 0 ↔ referenceWalkCollisionGreenFunction p = ∞ := by
    rw [← nonpos_iff_eq_zero, ← not_lt, l2CriticalInverseTemperature_pos_iff p ν hn]
    simp only [show ∃ s : ℝ, 0 < s ∧ Integrable (fun r : ℝ => Real.exp (s*r)) ν from
      ⟨a,ha,e⟩, and_true, not_lt, top_le_iff]
  exact ⟨h,(A3 p ν).trans h⟩

end
end DirectedPolymer.Internal.RecurrentCollisions.Proofs
