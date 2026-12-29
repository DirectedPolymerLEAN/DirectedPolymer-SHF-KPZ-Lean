module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
public import DirectedPolymer.PolymerComparisons.Providers.Support.ResultA4
public import DirectedPolymer.PolymerComparisons.Providers.Support.PlaneLog
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

theorem B6 : (
∀ {d₁ d₂ : ℕ+} (p₁ : PMF (LatticeSite d₁)) (p₂ : PMF (LatticeSite d₂))
  (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
  (β₁ β₂ : ℝ)
  (hExp₁ : Integrable (fun r : ℝ => Real.exp (β₁ * r)) ν₁)
  (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν₂)
  (h : ∀ N : ℕ, ConvexOrder (normalizedPointToPlanePartitionFunctionLaw p₁ ν₁ β₁ hExp₁ N)
    (normalizedPointToPlanePartitionFunctionLaw p₂ ν₂ β₂ hExp₂ N))
  (hAbs₁ : Integrable (fun r : ℝ => |r|) ν₁) (hAbs₂ : Integrable (fun r : ℝ => |r|) ν₂),
  normalizedFreeEnergy p₂ ν₂ β₂ hExp₂ hAbs₂ ≤ normalizedFreeEnergy p₁ ν₁ β₁ hExp₁ hAbs₁
) := by
  intro d f p q ν ξ hn hx β γ e g h h1 h2
  obtain ⟨_, ht⟩ := log_plane_law p ν β e h1
  obtain ⟨hi, ht'⟩ := log_plane_law q ξ γ g h2
  refine le_of_tendsto_of_tendsto' ht' ht fun n => ?_
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hle := (A4 _ _ (h n) (plane_law_facts p ν β e n).2.1 (plane_law_facts q ξ γ g n).2.1
    (-Real.log) (strictConcaveOn_log_Ioi.concaveOn.neg) (hi n).neg).2
  simpa only [Pi.neg_apply, integral_neg, neg_le_neg_iff] using hle

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
