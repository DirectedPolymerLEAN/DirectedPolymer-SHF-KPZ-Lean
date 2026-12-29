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

lemma prob_iff_min {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℕ → Ω → ℝ≥0∞) (hm : ∀ n, AEMeasurable (W n) P) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => P {x | ENNReal.ofReal ε < W n x}) atTop (𝓝 0)) ↔
    Tendsto (fun n => ∫⁻ x, min (W n x) 1 ∂P) atTop (𝓝 0) := by
  constructor
  · intro h
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    obtain ⟨a,ha,haε⟩ := exists_between hε
    have hat : a ≠ ∞ := (lt_of_lt_of_le haε le_top).ne
    have ht := tendsto_const_nhds (x := a) |>.add
      (h a.toReal (ENNReal.toReal_pos ha.ne' hat))
    rw [add_zero, ENNReal.ofReal_toReal hat] at ht
    filter_upwards [ht.eventually (gt_mem_nhds haε)] with n hn
    refine le_trans ?_ (le_of_lt hn)
    let s := {x | a < W n x}
    have hs : NullMeasurableSet s P := nullMeasurableSet_lt aemeasurable_const (hm n)
    have hb : (∫⁻ x, min (W n x) 1 ∂P) ≤
        ∫⁻ x, a + s.indicator (fun _ => (1 : ℝ≥0∞)) x ∂P := by
      apply lintegral_mono
      intro x
      dsimp only
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx]
        exact (min_le_right _ _).trans le_add_self
      · rw [Set.indicator_of_notMem hx, add_zero]
        exact (min_le_left _ _).trans (le_of_not_gt hx)
    refine hb.trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ,
      mul_one,lintegral_indicator₀ hs, setLIntegral_const,one_mul]
  · intro h ε hε
    let b := min (ENNReal.ofReal ε) 1
    have hb : 0 < b := lt_min (ENNReal.ofReal_pos.mpr hε) zero_lt_one
    have hbt : b ≠ ∞ := (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne
    have ht := (ENNReal.tendsto_mul (a := 0) (b := b⁻¹)
      (.inr (ENNReal.inv_ne_top.mpr hb.ne')) (.inr ENNReal.zero_ne_top)).comp
        (h.prodMk_nhds tendsto_const_nhds)
    simp only [Function.comp_def, zero_mul] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
    intro n
    refine le_trans ?_ (meas_ge_le_lintegral_div ((hm n).min (aemeasurable_const (b := 1))) hb.ne' hbt)
    exact measure_mono (fun x hx => min_le_min (le_of_lt (show ENNReal.ofReal ε < W n x from hx)) (le_refl (1 : ℝ≥0∞)))

end
end DirectedPolymer.Internal.EntropyCriteria.Proofs
