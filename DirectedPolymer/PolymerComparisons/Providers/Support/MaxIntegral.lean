module
public import DirectedPolymer.PolymerComparisons.PartitionFunctionIntegrabilityExponent
public import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Proofs
public section

/- Integrate over the level. First use the real layer cake formula for
almost surely finite variables, then pass to the supremum in time. -/
lemma upper_tail_integral {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ≥0∞) (hm : AEMeasurable X P)
    (hf : ∀ᵐ ζ ∂P, X ζ ≠ ∞) :
    (∫⁻ ζ, X ζ ∂P) = ∫⁻ a : ℝ in Set.Ioi 0, P {ζ | ENNReal.ofReal a < X ζ} := by
  have hn : 0 ≤ᵐ[P] fun ζ => (X ζ).toReal := ae_of_all _ fun _ => ENNReal.toReal_nonneg
  refine Eq.trans ?_ ((lintegral_eq_lintegral_meas_lt P hn hm.ennreal_toReal).trans ?_)
  · exact lintegral_congr_ae (hf.mono fun _ h => (ENNReal.ofReal_toReal h).symm)
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with a ha
  apply measure_congr
  filter_upwards [hf] with ζ hz
  exact propext (ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt ha) hz).symm

lemma integrate_crossing {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℕ → Ω → ℝ≥0∞)
    (hm : ∀ n, AEMeasurable (W n) P) (h1 : ∀ n, (∫⁻ ζ, W n ζ ∂P) = 1)
    (c : ℝ≥0∞) (hc : 0 < c) (hc' : c ≤ 1)
    (ht : ∀ N : ℕ, ∀ a : ℝ≥0∞, 0 < a → a < ∞ →
      P {ζ | ∃ m ≤ N, a < W m ζ} ≤ 2/c * P {ζ | a*c/2 < W N ζ}) :
    (∫⁻ ζ, ⨆ n, W n ζ ∂P) ≤ 4 / c^2 := by
  have hcf := (hc'.trans_lt ENNReal.one_lt_top).ne
  have hf (n : ℕ) : ∀ᵐ ζ ∂P, W n ζ ≠ ∞ :=
    (ae_lt_top' (hm n) ((h1 n).trans_lt ENNReal.one_lt_top).ne).mono fun _ h => h.ne
  let M (n : ℕ) (ζ : Ω) := ⨆ i : Fin (n+1), W i.val ζ
  have hmM (n : ℕ) : AEMeasurable (M n) P := AEMeasurable.iSup fun i => hm i.val
  have he (ζ : Ω) : (⨆ n, W n ζ) = ⨆ n, M n ζ := by
    apply le_antisymm
    · exact iSup_le fun n => le_iSup_of_le n
        (le_iSup_of_le (⟨n,by omega⟩ : Fin (n+1)) le_rfl)
    · exact iSup_le fun n => iSup_le fun i => le_iSup (fun n => W n ζ) i.val
  have hmo (ζ : Ω) : Monotone fun n => M n ζ := by
    intro n m h
    exact iSup_le fun i => le_iSup_of_le (⟨i.val,by omega⟩ : Fin (m+1)) le_rfl
  simp_rw [he]
  rw [lintegral_iSup' hmM (ae_of_all _ hmo)]
  apply iSup_le
  intro N
  have hfm : ∀ᵐ ζ ∂P, M N ζ ≠ ∞ := by
    filter_upwards [ae_all_iff.mpr hf] with ζ hζ
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin (N+1) => W i.val ζ) Finset.univ_nonempty
    exact (lt_of_le_of_lt (iSup_le (fun j => hi j (Finset.mem_univ _)))
      (lt_top_iff_ne_top.mpr (hζ i.val))).ne
  have hk := ENNReal.div_ne_top (by norm_num : (2:ℝ≥0∞) ≠ ∞) hc.ne'
  let Y (ζ : Ω) := (2/c) * W N ζ
  have hmY : AEMeasurable Y P := aemeasurable_const.mul (hm N)
  have hfY : ∀ᵐ ζ ∂P, Y ζ ≠ ∞ := (hf N).mono fun _ hz => ENNReal.mul_ne_top hk hz
  calc
    _ ≤ (2/c) * ∫⁻ ζ, Y ζ ∂P := by
      rw [upper_tail_integral P (M N) (hmM N) hfm, upper_tail_integral P Y hmY hfY,
        ← lintegral_const_mul' _ _ hk]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with t ht0
      have ht' := ht N (ENNReal.ofReal t) (ENNReal.ofReal_pos.mpr ht0) ENNReal.ofReal_lt_top
      refine le_trans (measure_mono ?_) (ht'.trans ?_)
      · intro ζ hζ
        obtain ⟨i,hi⟩ := lt_iSup_iff.mp (show ENNReal.ofReal t < M N ζ from hζ)
        exact ⟨i.val,by omega,hi⟩
      · apply mul_le_mul_right _ (2/c)
        apply measure_mono
        intro ζ hz
        change ENNReal.ofReal t < 2 / c * W N ζ
        rw [show 2 / c * W N ζ = W N ζ * 2 / c by
              simp only [div_eq_mul_inv]; ac_rfl,
            ENNReal.lt_div_iff_mul_lt (Or.inl hc.ne') (Or.inl hcf)]
        exact (ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))).mp hz
    _ = 4 / c^2 := by
      unfold Y
      rw [lintegral_const_mul' _ _ hk, h1, mul_one, ← pow_two]
      simp only [div_eq_mul_inv, mul_pow, ENNReal.inv_pow]
      norm_num

end
end DirectedPolymer.Internal.PolymerComparisons.Proofs
