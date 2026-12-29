module
public import DirectedPolymer.StoppedMoments.ValueAtFirstCrossing
public import DirectedPolymer.StoppedMoments.Providers.Support.Weighted
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.StoppedMoments.Proofs
public section

lemma choose_cutoff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hn : ∀ᵐ y ∂μ, 0 ≤ y) (hm : (∫ y, y ∂μ) = 1)
    (h₂ : MemLp (id : ℝ → ℝ) 2 μ) {c : ℝ} (hc : 0 < c) :
    ∃ L : ℝ, 1 ≤ L ∧
      4 * (∫ y, (max (y-L) 0)^2 ∂μ) ≤ c * variance (id : ℝ → ℝ) μ := by
  rcases (variance_nonneg id μ).eq_or_lt with hz | hv
  · refine ⟨1, le_rfl, ?_⟩
    have he : (fun y => (max (y-1) 0)^2) =ᵐ[μ] fun _ => (0 : ℝ) := by
      filter_upwards [ae_eq_integral_of_variance_eq_zero h₂ hz.symm] with y hy
      simp only [id_eq,hm] at hy
      simp [hy]
    rw [integral_congr_ae he, ← hz]
    simp
  let F := fun n : ℕ => fun y : ℝ => (max (y - n) 0)^2
  have ht : Tendsto (fun n => ∫ y, F n y ∂μ) atTop (𝓝 0) := by
    have hlim : ∀ᵐ y ∂μ, Tendsto (fun n => F n y) atTop (𝓝 0) := by
      refine ae_of_all _ fun y => tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop y)] with n h
      simp [F, max_eq_right (sub_nonpos.mpr h)]
    have hbound (n) : ∀ᵐ y ∂μ, ‖F n y‖ ≤ y^2 := by
      filter_upwards [hn] with y hy
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ (by positivity)) hy) _
    simpa using tendsto_integral_of_dominated_convergence (μ := μ) (F := F) (f := fun _ => 0)
      (fun y => y^2) (fun n => (show Measurable (F n) by unfold F; fun_prop).aestronglyMeasurable)
      h₂.integrable_sq hbound hlim
  obtain ⟨n, hn', hl⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (ht.eventually (gt_mem_nhds (show 0 < c * variance id μ / 4 by positivity)))).exists
  exact ⟨n, by exact_mod_cast hn', by change 4 * (∫ y, F n y ∂μ) ≤ _; linarith⟩

end
end DirectedPolymer.Internal.StoppedMoments.Proofs
