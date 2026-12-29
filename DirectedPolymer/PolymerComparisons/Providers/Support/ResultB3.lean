module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
public import DirectedPolymer.PolymerComparisons.Providers.Support.PathExhaustion
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

theorem B3 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
  (β₁ β₂ : ℝ)
  (hExp₁ : Integrable (fun r : ℝ => Real.exp (β₁ * r)) ν₁)
  (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν₂)
  (h : ConvexOrder (ν₁.map (fun r => (normalizedDisorderWeight ν₁ β₁ hExp₁ r).val))
    (ν₂.map (fun r => (normalizedDisorderWeight ν₂ β₂ hExp₂ r).val))) (N : ℕ),
  ConvexOrder (normalizedPointToPlanePartitionFunctionLaw p ν₁ β₁ hExp₁ N)
    (normalizedPointToPlanePartitionFunctionLaw p ν₂ β₂ hExp₂ N)
) := by
  intro d p ν ξ hn hx β γ eb eg h N
  obtain ⟨hp, hpos, hi, hmean⟩ := plane_law_facts p ν β eb N
  obtain ⟨hq, hpos', hi', hmean'⟩ := plane_law_facts p ξ γ eg N
  apply (A2 _ _ hi hi' (hpos.mono fun _ h => h.le) (hpos'.mono fun _ h => h.le)).mpr
  refine ⟨hmean.trans hmean'.symm, ?_⟩
  intro a ha
  rw [integral_min_plane_law p ν β eb N a ha, integral_min_plane_law p ξ γ eg N a ha]
  apply ENNReal.toReal_mono (cap_lintegral_finite _ _ a)
  rw [finite_path_exhaustion p ν β eb, finite_path_exhaustion p ξ γ eg]
  exact iSup_mono fun S => compare_paths p ν ξ β γ eb eg h 0 N (Nat.zero_le _) 0 S a ha

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
