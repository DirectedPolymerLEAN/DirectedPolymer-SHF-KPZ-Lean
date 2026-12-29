module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
public import DirectedPolymer.PolymerComparisons.Providers.Support.PlaneLaw
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

theorem B2 : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β₁ β₂ : ℝ) (h₁ : 0 ≤ β₁) (h₁₂ : β₁ ≤ β₂)
  (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν) (N : ℕ),
  let hExp₁ := integrable_exp_mul_of_nonneg_of_le (X := id) hExp₂ h₁ h₁₂
  ConvexOrder (normalizedPointToPlanePartitionFunctionLaw p ν β₁ hExp₁ N)
    (normalizedPointToPlanePartitionFunctionLaw p ν β₂ hExp₂ N)
) := by
  intro d p ν hν β γ hb hbg eg N eb
  obtain ⟨hp, hpos, hi, hmean⟩ := plane_law_facts p ν β eb N
  obtain ⟨hq, hpos', hi', hmean'⟩ := plane_law_facts p ν γ eg N
  apply (A2 _ _ hi hi' (hpos.mono fun _ h => h.le) (hpos'.mono fun _ h => h.le)).mpr
  refine ⟨hmean.trans hmean'.symm, ?_⟩
  intro a ha
  rw [integral_min_plane_law p ν β eb N a ha, integral_min_plane_law p ν γ eg N a ha]
  obtain ⟨hl, hd⟩ := FreeEnergyAndL2.canonicalEnergyLaw d ν
  exact ENNReal.toReal_mono (cap_lintegral_finite _ _ a)
    (lintegral_min_normalizedPointToPlanePartitionFunction_le_of_inverseTemperature_le
      p ν β γ hb hbg eg _ _ hd hl 0 N (Nat.zero_le _) 0 (ENNReal.ofReal a))

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
