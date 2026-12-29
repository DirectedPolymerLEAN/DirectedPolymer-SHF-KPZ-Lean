module
public import DirectedPolymer.EntropyCriteria.DisorderMassAtEssentialSupremum
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.EntropyCriteria.Proofs
public section

open InformationTheory

theorem B1 : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (_hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν),
  let νβ := ν.tilted (fun r => β * r)
  let D := InformationTheory.klDiv νβ ν
  (D = ∞ ↔ ¬ Integrable (fun r : ℝ => β * r) νβ) ∧
  (Integrable (fun r : ℝ => β * r) νβ →
    D = ENNReal.ofReal ((∫ r, β * r ∂νβ) - cgf id ν β))
) := by
  intro ν hν β hExp
  let f := fun r : ℝ => β * r
  let μ := ν.tilted f
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_tilted (f := f) hExp
  have ha : μ ≪ ν := tilted_absolutelyContinuous ν f
  have he : llr μ ν =ᵐ[μ] fun r => f r - cgf id ν β :=
    ha.ae_le (log_rnDeriv_tilted_left_self (f := f) hExp)
  have hc : Integrable (fun _ : ℝ => cgf id ν β) μ := integrable_const _
  have hiff : Integrable (llr μ ν) μ ↔ Integrable f μ := by
    rw [integrable_congr he]
    exact ⟨fun h => by simpa only [Pi.add_def, sub_add_cancel] using h.add hc,
      fun h => h.sub hc⟩
  change (klDiv μ ν = ∞ ↔ ¬ Integrable f μ) ∧ (Integrable f μ →
    klDiv μ ν = ENNReal.ofReal ((∫ r, f r ∂μ) - cgf id ν β))
  refine ⟨by rw [klDiv_eq_top_iff, hiff, imp_iff_right ha], fun h => ?_⟩
  rw [klDiv_of_ac_of_integrable ha (hiff.mpr h), integral_congr_ae he,
    integral_sub h hc, integral_const]
  simp

end
end DirectedPolymer.Internal.EntropyCriteria.Proofs
