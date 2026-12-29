module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
public import DirectedPolymer.PolymerComparisons.Providers.Support.PlaneLaw
public import DirectedPolymer.CriticalInverseTemperature.Providers.Support.Phases
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

theorem B5 : (
∀ {d₁ d₂ : ℕ+} (p₁ : PMF (LatticeSite d₁)) (p₂ : PMF (LatticeSite d₂))
  (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
  (β₁ β₂ : ℝ)
  (hExp₁ : Integrable (fun r : ℝ => Real.exp (β₁ * r)) ν₁)
  (hExp₂ : Integrable (fun r : ℝ => Real.exp (β₂ * r)) ν₂)
  (h : ∀ N : ℕ, ConvexOrder (normalizedPointToPlanePartitionFunctionLaw p₁ ν₁ β₁ hExp₁ N)
    (normalizedPointToPlanePartitionFunctionLaw p₂ ν₂ β₂ hExp₂ N))
  {Ω₁ : Type u} [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
  (ω₁ : (ℕ+ × LatticeSite d₁) → Ω₁ → ℝ)
  (hIndep₁ : iIndepFun ω₁ P₁) (hLaw₁ : ∀ j, IdentDistrib (ω₁ j) id P₁ ν₁)
  (x₁ : LatticeSite d₁)
  {Ω₂ : Type v} [MeasurableSpace Ω₂] (P₂ : Measure Ω₂) [IsProbabilityMeasure P₂]
  (ω₂ : (ℕ+ × LatticeSite d₂) → Ω₂ → ℝ)
  (hIndep₂ : iIndepFun ω₂ P₂) (hLaw₂ : ∀ j, IdentDistrib (ω₂ j) id P₂ ν₂)
  (x₂ : LatticeSite d₂),
  (WeakDisorder p₂ ν₂ β₂ hExp₂ P₂ ω₂ x₂ → WeakDisorder p₁ ν₁ β₁ hExp₁ P₁ ω₁ x₁) ∧
  (StrongDisorder p₁ ν₁ β₁ hExp₁ P₁ ω₁ x₁ → StrongDisorder p₂ ν₂ β₂ hExp₂ P₂ ω₂ x₂)
) := by
  intro d f p q ν ξ hn hx β γ e g hord Ω m P hp ω hi hl x Ω' m' Q hq η hj hk y
  have hs : StrongDisorder p ν β e P ω x → StrongDisorder q ξ γ g Q η y := by
    rw [(disorderPhases_iff_canonical p ν β e P ω hi hl x).2,
        (disorderPhases_iff_canonical q ξ γ g Q η hj hk y).2]
    obtain ⟨hl1, hi1⟩ := FreeEnergyAndL2.canonicalEnergyLaw d ν
    obtain ⟨hl2, hi2⟩ := FreeEnergyAndL2.canonicalEnergyLaw f ξ
    rw [strongDisorder_iff_tendsto_lintegral_min_one_zero p ν β e _ _ hi1 hl1,
        strongDisorder_iff_tendsto_lintegral_min_one_zero q ξ γ g _ _ hi2 hl2]
    intro ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
    intro n
    obtain ⟨hp1, hp2, hp3, _⟩ := plane_law_facts p ν β e n
    obtain ⟨hq1, hq2, hq3, _⟩ := plane_law_facts q ξ γ g n
    have hc := ((A2 _ _ hp3 hq3 (hp2.mono fun _ h => h.le)
      (hq2.mono fun _ h => h.le)).mp (hord n)).2 1 zero_le_one
    rw [integral_min_plane_law p ν β e n 1 zero_le_one,
        integral_min_plane_law q ξ γ g n 1 zero_le_one] at hc
    have hle := ENNReal.ofReal_le_ofReal hc
    rw [ENNReal.ofReal_toReal (cap_lintegral_finite _ _ 1), ENNReal.ofReal_toReal (cap_lintegral_finite _ _ 1)] at hle
    simp only [ENNReal.ofReal_one] at hle
    exact hle
  rw [CriticalInverseTemperature.weak_iff_not_strong p ν β e P ω hi hl x,
      CriticalInverseTemperature.weak_iff_not_strong q ξ γ g Q η hj hk y]
  exact ⟨mt hs, hs⟩

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
