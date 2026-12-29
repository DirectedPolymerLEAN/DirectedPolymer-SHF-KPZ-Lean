module
public import DirectedPolymer.StoppedMoments.ValueAtFirstCrossing
public import DirectedPolymer.StoppedMoments.Providers.Support.ResultB1
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.StoppedMoments.Proofs
public section

lemma small_crossing_mean {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℕ → Ω → ℝ≥0∞) (hw : ∀ n, AEMeasurable (W n) P)
    (hint : (∫⁻ ζ, ⨆ n, W n ζ ∂P) < ∞) :
    ∃ A : ℝ, 1 < A ∧ (∫⁻ ζ, valueAtFirstCrossing W (ENNReal.ofReal A) ζ ∂P) ≤ 1 / 2 := by
  let M := fun ζ => ⨆ n, W n ζ
  have hm : AEMeasurable M P := AEMeasurable.iSup hw
  let Y := hm.mk M
  have hY : Measurable Y := hm.measurable_mk
  let F := fun n : ℕ => {ζ | (n : ℝ≥0∞) ≤ Y ζ}.indicator Y
  have he : M =ᵐ[P] Y := hm.ae_eq_mk
  have hf : (∫⁻ ζ, Y ζ ∂P) ≠ ∞ := (lintegral_congr_ae he).symm.trans_ne hint.ne
  have ht : Tendsto (fun n => ∫⁻ ζ, F n ζ ∂P) atTop (𝓝 0) := by
    have ht' : ∀ᵐ ζ ∂P, Tendsto (fun n => F n ζ) atTop (𝓝 0) := by
      filter_upwards [ae_lt_top hY hf] with ζ hz
      obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hz.ne
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop k] with n hn
      have h : Y ζ < (n : ℝ≥0∞) := hk.trans_le (Nat.cast_le.mpr hn)
      exact (Set.indicator_of_notMem (s := {ζ | (n : ℝ≥0∞) ≤ Y ζ}) h.not_ge Y).symm
    simpa only [lintegral_zero] using
      tendsto_lintegral_of_dominated_convergence (f := fun _ => 0) Y
        (fun n => hY.indicator (measurableSet_le measurable_const hY))
        (fun n => ae_of_all P fun ζ => Set.indicator_le_self _ _ _) hf ht'
  obtain ⟨n, hn, hn'⟩ := ((eventually_gt_atTop (1 : ℕ)).and
    (ht.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < 1 / 2 by norm_num)))).exists
  refine ⟨n, by exact_mod_cast hn, le_trans (lintegral_mono_ae ?_) hn'.le⟩
  filter_upwards [he] with ζ hζ
  rw [ENNReal.ofReal_natCast]
  by_cases h : firstCrossingTime W (n : ℝ≥0∞) ζ = ⊤
  · rw [(B1 W n ζ).2.2.1 h]
    exact zero_le
  · obtain ⟨j,hj⟩ := WithTop.ne_top_iff_exists.mp h
    have hhit := ((B1 W n ζ).1 j).mp hj.symm
    have hle : W j ζ ≤ Y ζ := (le_iSup (fun i => W i ζ) j).trans_eq hζ
    rw [(B1 W n ζ).2.2.2 j hj.symm]
    exact hle.trans_eq (Set.indicator_of_mem (s := {ζ | (n : ℝ≥0∞) ≤ Y ζ})
      (hhit.2.1.trans hle) Y).symm

end
end DirectedPolymer.Internal.StoppedMoments.Proofs
