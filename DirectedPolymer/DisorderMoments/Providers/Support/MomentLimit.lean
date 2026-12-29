module

public import DirectedPolymer.CollisionSecondMoments
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Independence.Integration

public import DirectedPolymer.DisorderMoments.Providers.Support.AtZero
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology RealInnerProductSpace BoundedContinuousFunction
universe uι u v uα uγ
namespace DirectedPolymer.Internal.DisorderMoments.Proofs
public section


theorem pow_enorm_integral {ν : Measure ℝ} {h : ℝ} (hh : 0 < h)
    {F : ℝ → ℝ} (hm : Measurable F) (hi : MemLp F (ENNReal.ofReal h) ν) :
    (∫⁻ x, ‖F x‖ₑ ^ h ∂ν) = ENNReal.ofReal (∫ x, |F x| ^ h ∂ν) := by
  rw [ofReal_integral_eq_lintegral_ofReal ((realLp_iff hm hh).mp hi)
    (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _)]
  apply lintegral_congr
  intro x
  rw [← ofReal_norm,Real.norm_eq_abs,ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hh.le]

theorem fatou_at_infinity {ν : Measure ℝ} {h : ℝ} (hh : 0 < h)
    {F : ℝ → ℝ → ℝ} (hm : ∀ t, Measurable (F t))
    {X : ℝ → ℝ} (hx : Measurable X) (hi : ¬ MemLp X (ENNReal.ofReal h) ν)
    (ht : ∀ᵐ x ∂ν, Tendsto (fun t => F t x) (𝓝[>] 0) (𝓝 (X x))) :
    Tendsto (fun t => ∫⁻ x, ‖F t x‖ₑ ^ h ∂ν) (𝓝[>] 0) (𝓝 ⊤) := by
  have h0 := ENNReal.ofReal_ne_zero_iff.mpr hh
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top h0 ENNReal.ofReal_ne_top
    hx.aestronglyMeasurable, ENNReal.toReal_ofReal hh.le, not_lt, top_le_iff] at hi
  have hle := lintegral_liminf_le (μ := ν) (u := 𝓝[>] (0:ℝ))
    (f := fun t x => ‖F t x‖ₑ ^ h) (fun t => (hm t).enorm.pow_const _)
  have he : (fun x => liminf (fun t => ‖F t x‖ₑ ^ h) (𝓝[>] 0)) =ᵐ[ν] fun x => ‖X x‖ₑ ^ h := by
    filter_upwards [ht] with x htx
    exact ((htx.enorm).ennrpow_const h).liminf_eq
  rw [lintegral_congr_ae he,hi] at hle
  exact tendsto_order.mpr ⟨fun a ha => eventually_lt_of_lt_liminf (ha.trans_le hle),
    fun _ ha => False.elim (not_top_lt ha)⟩

theorem small_lower_moment {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {F : ℝ → ℝ → ℝ} (hm : ∀ t, Measurable (F t))
    (ht : ∀ x, Tendsto (fun t => F t x) (𝓝[>] 0) (𝓝 0))
    {p q : ℝ} (hq : 0 < q) (hp : q < p) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), MemLp (F t) (ENNReal.ofReal p) ν →
      (∫ x, |F t x| ^ q ∂ν) ≤ ε * (1 + ∫ x, |F t x| ^ p ∂ν) := by
  let R := (ε⁻¹) ^ ((p-q)⁻¹)
  have hR : 0 < R := by unfold R; positivity
  let H := fun t x => max (|F t x| ^ q - ε * |F t x| ^ p) 0
  have hH : ∀ t, Measurable (H t) := by
    intro t
    dsimp only [H]
    fun_prop
  have hd : ∀ t x, ‖H t x‖ ≤ R ^ q := by
    intro t x
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ H t x from le_max_right _ _)]
    refine max_le ?_ (Real.rpow_nonneg hR.le _)
    rcases le_or_gt |F t x| R with h | h
    · exact (sub_le_self _ (mul_nonneg he.le (Real.rpow_nonneg (abs_nonneg _) _))).trans
        (Real.rpow_le_rpow (abs_nonneg _) h hq.le)
    have h1 := Real.rpow_le_rpow hR.le h.le (sub_nonneg.mpr hp.le)
    have h2 := hR.trans h
    unfold R at h1
    rw [← Real.rpow_mul (by positivity),inv_mul_cancel₀ (sub_pos.mpr hp).ne',
      Real.rpow_one,Real.rpow_sub h2,le_div_iff₀ (Real.rpow_pos_of_pos h2 _),
      inv_mul_le_iff₀ he] at h1
    exact (sub_nonpos.mpr h1).trans (Real.rpow_nonneg hR.le _)
  have hlim : Tendsto (fun t => ∫ x, H t x ∂ν) (𝓝[>] 0) (𝓝 (∫ _ : ℝ, (0:ℝ) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => R ^ q)
      (Eventually.of_forall fun t => (hH t).aestronglyMeasurable)
      (Eventually.of_forall fun t => Eventually.of_forall (hd t)) (integrable_const _)
      (Eventually.of_forall fun x => ?_)
    have h1 := (ht x).abs.rpow_const (Or.inr hq.le)
    have h2 := (ht x).abs.rpow_const (Or.inr (hq.trans hp).le)
    simpa only [abs_zero,Real.zero_rpow hq.ne',Real.zero_rpow (hq.trans hp).ne',
      mul_zero,sub_zero,max_self] using (h1.sub (h2.const_mul ε)).max (tendsto_const_nhds (x := (0:ℝ)))
  rw [integral_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds he)] with t hI hf
  have h1 := (realLp_iff (hm t) hq).mp (hf.mono_exponent (ENNReal.ofReal_le_ofReal hp.le))
  have h2 := (realLp_iff (hm t) (hq.trans hp)).mp hf
  have h3 : Integrable (H t) ν := (integrable_const (R^q)).mono' (hH t).aestronglyMeasurable
    (Eventually.of_forall (hd t))
  have hle := integral_mono (h1.sub (h2.const_mul ε)) h3
    (show (fun x => |F t x| ^ q) - (fun x => ε * |F t x| ^ p) ≤ H t from fun x => le_max_left _ _)
  simp only [Pi.sub_apply] at hle
  rw [integral_sub h1 (h2.const_mul ε),integral_const_mul] at hle
  linarith

theorem large_lower_obstruction {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {F : ℝ → ℝ → ℝ} (hm : ∀ t, Measurable (F t))
    (ht : ∀ x, Tendsto (fun t => F t x) (𝓝[>] 0) (𝓝 0))
    {p : ℝ} (hp : 0 < p)
    (hi : ∀ᶠ t in 𝓝[>] (0 : ℝ), MemLp (F t) (ENNReal.ofReal p) ν)
    (hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), (∫ x, |F t x| ^ (2 : ℝ) ∂ν) = 1) :
    Tendsto (fun t => ∫⁻ x, ‖F t x‖ₑ ^ p ∂ν) (𝓝[>] 0)
      (𝓝 (if p < 2 then 0 else if p = 2 then 1 else ⊤)) := by
  split_ifs with h h'
  · have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), MemLp (F t) (ENNReal.ofReal 2) ν := by
      filter_upwards [hs] with t ht'
      rw [realLp_iff (hm t) (by norm_num)]
      exact Integrable.of_integral_ne_zero (by rw [ht']; norm_num)
    have hl : Tendsto (fun t => ∫ x, |F t x| ^ p ∂ν) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun t =>
        ha.trans_le (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _), ?_⟩
      intro ε hε
      filter_upwards [small_lower_moment (ν := ν) hm ht hp h (by positivity : 0 < ε/3), hs, he]
        with t hle hs' he'
      have hl' := hle he'
      rw [hs'] at hl'
      linarith
    have hl' := ENNReal.tendsto_ofReal hl
    rw [ENNReal.ofReal_zero] at hl'
    exact hl'.congr' (hi.mono fun t hti => (pow_enorm_integral hp (hm t) hti).symm)
  · subst p
    apply tendsto_const_nhds.congr'
    filter_upwards [hi,hs] with t hti hts
    rw [pow_enorm_integral hp (hm t) hti, hts, ENNReal.ofReal_one]
  · have hl : Tendsto (fun t => ∫ x, |F t x| ^ p ∂ν) (𝓝[>] 0) atTop := by
      apply tendsto_atTop.mpr
      intro b
      have hb : 0 < 1 + |b| := by positivity
      filter_upwards [small_lower_moment (ν := ν) hm ht (by norm_num : (0:ℝ)<2)
        (lt_of_le_of_ne (le_of_not_gt h) (Ne.symm h')) (inv_pos.mpr hb), hs, hi]
        with t hle hs' hi'
      have hl' := hle hi'
      rw [hs', le_inv_mul_iff₀ hb] at hl'
      linarith [le_abs_self b]
    exact (ENNReal.tendsto_ofReal_atTop.comp hl).congr'
      (hi.mono fun t hti => (pow_enorm_integral hp (hm t) hti).symm)

end
end DirectedPolymer.Internal.DisorderMoments.Proofs
