module
public import DirectedPolymer.EntropyCriteria.DisorderMassAtEssentialSupremum
public import DirectedPolymer.EntropyCriteria.Providers.Support.Truncation
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.EntropyCriteria.Proofs
public section

theorem A1 : (
∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (W : ℕ → Ω → ℝ≥0∞) (_hMeas : ∀ N, AEMeasurable (W N) P)
  (_hMean : ∀ N, (∫⁻ η, W N η ∂P) = 1),
  let Ptilde := fun N => P.withDensity (W N)
  (∀ ε : ℝ, 0 < ε →
    Tendsto (fun N => P {η | ENNReal.ofReal ε < W N η}) atTop (𝓝 0)) ↔
  (∀ L : ℝ, 0 < L →
    Tendsto (fun N => Ptilde N {η | ENNReal.ofReal L < W N η}) atTop (𝓝 1))
) := by
  intro Ω _ P _ W hm hmean
  let Q := fun n => P.withDensity (W n)
  have hq (n : ℕ) : IsProbabilityMeasure (Q n) :=
    ⟨by dsimp only [Q]; rw [withDensity_apply' _ _, Measure.restrict_univ, hmean]⟩
  let s (L : ℝ) (n : ℕ) := {x | ENNReal.ofReal L < W n x}
  have hs (L : ℝ) (n : ℕ) : NullMeasurableSet (s L n) P :=
    nullMeasurableSet_lt aemeasurable_const (hm n)
  have hc (L : ℝ) (n : ℕ) : Q n (s L n)ᶜ = 1 - Q n (s L n) :=
    prob_compl_eq_one_sub₀ ((hs L n).mono_ac (withDensity_absolutelyContinuous _ _))
  dsimp only
  rw [prob_iff_min P W hm]
  constructor
  · intro h L _
    let K := 1 + ENNReal.ofReal L
    have hK : K ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩
    have hu := (ENNReal.tendsto_mul (a := K) (b := 0)
      (.inr ENNReal.zero_ne_top) (.inr hK)).comp (tendsto_const_nhds.prodMk_nhds h)
    simp only [Function.comp_def, mul_zero] at hu
    have ht : Tendsto (fun n => Q n (s L n)ᶜ) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => bot_le)
      intro n
      dsimp only [Q]
      rw [withDensity_apply', ← lintegral_const_mul' _ _ hK]
      refine le_trans ?_ (setLIntegral_le_lintegral (s L n)ᶜ _)
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem₀ (hs L n).compl] with x hx
      have hL : W n x ≤ ENNReal.ofReal L := le_of_not_gt hx
      rcases le_total (W n x) 1 with h1|h1
      · rw [min_eq_left h1]
        exact le_mul_of_one_le_left' le_self_add
      · rw [min_eq_right h1, mul_one]
        exact hL.trans le_add_self
    have hz := (ENNReal.tendsto_sub (a := 1) (b := 0) (.inl ENNReal.one_ne_top)).comp
      (tendsto_const_nhds.prodMk_nhds ht)
    simp only [Function.comp_def, tsub_zero] at hz
    apply hz.congr
    exact fun n => by
      change 1 - Q n (s L n)ᶜ = Q n (s L n)
      rw [← prob_compl_eq_one_sub₀ (((hs L n).mono_ac (withDensity_absolutelyContinuous P (W n))).compl), compl_compl]
  · intro h
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    obtain ⟨L,hL,hb⟩ : ∃ L : ℝ, 0 < L ∧ (ENNReal.ofReal L)⁻¹ < ε := by
      obtain ⟨L,hL,hb⟩ := ((eventually_gt_atTop (0 : ℝ)).and
        (ENNReal.tendsto_ofReal_atTop.eventually
        (lt_mem_nhds (show ε⁻¹ < ∞ from ENNReal.inv_lt_top.mpr hε)))).exists
      exact ⟨L,hL,ENNReal.inv_lt_iff_inv_lt.mpr hb⟩
    have ht := (ENNReal.tendsto_sub (a := 1) (b := 1) (.inl ENNReal.one_ne_top)).comp
      (tendsto_const_nhds.prodMk_nhds (h L hL))
    have hl := (tendsto_const_nhds (x := (ENNReal.ofReal L)⁻¹)).add ht
    simp only [Function.comp_def, tsub_self, add_zero] at hl
    filter_upwards [hl.eventually (gt_mem_nhds hb)] with n hn
    refine le_trans ?_ (le_of_lt hn)
    rw [← lintegral_add_compl₀ _ (hs L n)]
    apply add_le_add
    · refine le_trans (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) (fun _ => min_le_right _ _)) ?_
      rw [setLIntegral_const, one_mul]
      refine le_trans (measure_mono (show s L n ⊆ {x | ENNReal.ofReal L ≤ W n x}
          from fun x hx => le_of_lt (show ENNReal.ofReal L < W n x from hx))) ?_
      simpa [hmean] using meas_ge_le_lintegral_div (hm n)
        (ENNReal.ofReal_pos.mpr hL).ne' ENNReal.ofReal_ne_top
    · refine le_trans (lintegral_mono (g := W n) (fun _ => min_le_left _ _)) ?_
      exact (withDensity_apply' (μ := P) (W n) (s L n)ᶜ).symm.le.trans (hc L n).le

end
end DirectedPolymer.Internal.EntropyCriteria.Proofs
