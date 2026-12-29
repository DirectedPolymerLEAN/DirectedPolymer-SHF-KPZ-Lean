module
public import DirectedPolymer.NegativeMoments.Providers.Support.ShiftBound
import Mathlib.Tactic
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FreeEnergyAndL2
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.NegativeMoments.Proofs
public section

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

lemma inverse_integral_fatou {X : ℕ → Ω → ℝ≥0∞} {Z : Ω → ℝ≥0∞} (r : ℝ)
    (hX : ∀ i, Measurable (X i)) (s : Set Ω)
    (h : ∀ᵐ z ∂P, Tendsto (fun n => X n z) atTop (𝓝 (Z z)))
    {B : ℝ≥0∞} (hb : ∀ i, (∫⁻ z in s, X i z ^ (-r) ∂P) ≤ B) :
    (∫⁻ z in s, Z z ^ (-r) ∂P) ≤ B := by
  have he : (fun z => Z z ^ (-r)) =ᵐ[P.restrict s]
      (fun z => liminf (fun n => X n z ^ (-r)) atTop) := by
    filter_upwards [ae_restrict_of_ae h] with z hz
    exact (ENNReal.continuous_rpow_const.continuousAt.tendsto.comp hz).liminf_eq.symm
  rw [lintegral_congr_ae he]
  refine (lintegral_liminf_le (fun i => (hX i).pow_const (-r))).trans ?_
  exact liminf_le_of_frequently_le (Eventually.of_forall hb).frequently

lemma remove_shift {X Z : Ω → ℝ≥0∞} {r : ℝ} (hr : 0 < r)
    (hX : Measurable X) (s : Set Ω)
    (h : ∀ c : ℝ, 0 < c →
      (∫⁻ z in s, (X z + ENNReal.ofReal c) ^ (-r) ∂P) ≤
        ∫⁻ z in s, (Z z + ENNReal.ofReal c) ^ (-r) ∂P) :
    (∫⁻ z in s, X z ^ (-r) ∂P) ≤ ∫⁻ z in s, Z z ^ (-r) ∂P := by
  let c := fun n : ℕ => 1 / ((n:ℝ)+1)
  refine inverse_integral_fatou (X := fun n z => X z + ENNReal.ofReal (c n)) r
    (fun i => hX.add_const _) s ?_ ?_
  · have hc : Tendsto (fun n => ENNReal.ofReal (c n)) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero, Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto 0).comp
          (show Tendsto c atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat)
    exact ae_of_all P fun z => by simpa only [add_zero] using
      (tendsto_const_nhds (x := X z)).add hc
  · intro n
    refine (h (c n) (by unfold c; positivity)).trans (lintegral_mono fun z => ?_)
    exact inv_pow_anti hr le_self_add

lemma inverse_event_bounds [IsProbabilityMeasure P] {F : Filtration ℕ mΩ} {W : ℕ → Ω → ℝ≥0∞} {Z : Ω → ℝ≥0∞}
    (hm : Martingale (fun i z => (W i z).toReal) F P)
    (hw : ∀ i, Measurable (W i)) (ht : ∀ i, ∀ᵐ z ∂P, W i z ≠ ∞)
    (hl : ∀ᵐ z ∂P, Tendsto (fun n => W n z) atTop (𝓝 (Z z)))
    {r : ℝ} (hr : 0 < r) {k : ℕ} {s : Set Ω} (hs : MeasurableSet[F k] s) :
    (∀ n, k ≤ n → (∫⁻ z in s, W k z ^ (-r) ∂P) ≤ ∫⁻ z in s, W n z ^ (-r) ∂P) ∧
    (∫⁻ z in s, W k z ^ (-r) ∂P) ≤ ∫⁻ z in s, Z z ^ (-r) ∂P := by
  refine ⟨fun n hn => remove_shift hr (hw k) s
    (fun _ hc => shifted_set_le hm hw ht hc hr hn hs), remove_shift hr (hw k) s ?_⟩
  intro c hc
  have hlim : Tendsto (fun n => ∫⁻ z in s, (W n z + ENNReal.ofReal c)^(-r) ∂P) atTop
      (𝓝 (∫⁻ z in s, (Z z + ENNReal.ofReal c)^(-r) ∂P)) := by
    apply tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal c ^ (-r))
    · exact fun n => ((hw n).add_const _).pow_const _
    · exact fun _ => ae_of_all _ fun _ => inv_pow_anti hr le_add_self
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_ne_zero
        (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top) (measure_ne_top _ _)
    · filter_upwards [ae_restrict_of_ae hl] with z hz
      exact ENNReal.continuous_rpow_const.continuousAt.tendsto.comp (hz.add tendsto_const_nhds)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    ((eventually_ge_atTop k).mono fun n hn => shifted_set_le hm hw ht hc hr hn hs)

end
end DirectedPolymer.Internal.NegativeMoments.Proofs
