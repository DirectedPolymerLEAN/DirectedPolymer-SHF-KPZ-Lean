module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
public import DirectedPolymer.PolymerComparisons.Providers.Support.ResultA1
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

theorem A2 : (
∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (hμ : Integrable (id : ℝ → ℝ) μ) (hν : Integrable (id : ℝ → ℝ) ν)
  (hμ₀ : ∀ᵐ r ∂μ, 0 ≤ r) (hν₀ : ∀ᵐ r ∂ν, 0 ≤ r),
  ConvexOrder μ ν ↔
    (∫ r, r ∂μ) = (∫ r, r ∂ν) ∧
    ∀ a : ℝ, 0 ≤ a → (∫ r, min r a ∂ν) ≤ ∫ r, min r a ∂μ
) := by
  intro μ ν hP hQ hμ hν hp hq
  rw [A1 μ ν hμ hν]
  have part (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
      (hi : Integrable (id : ℝ → ℝ) ρ) (a : ℝ) :
      (∫ r, max (r - a) 0 ∂ρ) = (∫ r, r ∂ρ) - ∫ r, min r a ∂ρ := by
    rw [← integral_sub (show Integrable (fun r : ℝ => r) ρ from hi)
      (show Integrable (fun r : ℝ => min r a) ρ from hi.inf (integrable_const a))]
    exact integral_congr_ae (ae_of_all _ (fun r => by
      rcases le_total r a with h | h
      · simp [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
      · simp [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]))
  apply and_congr_right
  intro he
  simp_rw [part μ hμ, part ν hν, he, sub_le_sub_iff_left]
  refine ⟨fun h a _ => h a, fun h a => ?_⟩
  rcases le_total 0 a with ha | ha
  · exact h a ha
  have eq (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρ : ∀ᵐ r ∂ρ, 0 ≤ r) :
      (∫ r, min r a ∂ρ) = a := by
    calc
      _ = ∫ _ : ℝ, a ∂ρ := integral_congr_ae (hρ.mono fun _ hr => min_eq_right (ha.trans hr))
      _ = a := by simp
  rw [eq μ hp, eq ν hq]

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
