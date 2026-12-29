module

public import DirectedPolymer.CollisionSecondMoments
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Independence.Integration

import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology RealInnerProductSpace BoundedContinuousFunction
universe uι u v uα uγ
namespace DirectedPolymer.Internal.DisorderMoments.Proofs
public section


theorem realLp_iff {ν : Measure ℝ} {F : ℝ → ℝ} (hf : Measurable F)
    {h : ℝ} (hh : 0 < h) :
    MemLp F (ENNReal.ofReal h) ν ↔ Integrable (fun x => |F x| ^ h) ν := by
  have h0 := ENNReal.ofReal_ne_zero_iff.mpr hh
  have hi := memLp_norm_rpow_iff (μ := ν) (p := ENNReal.ofReal h) hf.aestronglyMeasurable
      h0 ENNReal.ofReal_ne_top
  rw [ENNReal.div_self h0 ENNReal.ofReal_ne_top, memLp_one_iff_integrable,
      ENNReal.toReal_ofReal hh.le] at hi
  simpa only [Real.norm_eq_abs] using hi.symm

theorem dominate_zero {ν : Measure ℝ} {h : ℝ} (hh : 0 < h)
    {F : ℝ → ℝ → ℝ} (hm : ∀ t, Measurable (F t))
    (ht : ∀ x, Tendsto (fun t => F t x) (𝓝[>] 0) (𝓝 0))
    {D : ℝ → ℝ} (hD : MemLp D (ENNReal.ofReal h) ν)
    (hd : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, |F t x| ≤ D x) :
    Tendsto (fun t => eLpNorm (F t) (ENNReal.ofReal h) ν) (𝓝[>] 0) (𝓝 0) := by
  have h0 := ENNReal.ofReal_ne_zero_iff.mpr hh
  have hf := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top h0 ENNReal.ofReal_ne_top hD.eLpNorm_lt_top
  rw [ENNReal.toReal_ofReal hh.le] at hf
  have hc : Tendsto (fun t => ∫⁻ x, ‖F t x‖ₑ ^ h ∂ν) (𝓝[>] 0) (𝓝 (∫⁻ _x : ℝ, (0 : ℝ≥0∞) ∂ν)) := by
    apply tendsto_lintegral_filter_of_dominated_convergence (fun x => ‖D x‖ₑ ^ h) _ _ hf.ne
    · exact Eventually.of_forall fun x => by
        simpa only [enorm_zero, ENNReal.zero_rpow_of_pos hh] using ((ht x).enorm.ennrpow_const h)
    · exact Eventually.of_forall fun t => (hm t).enorm.pow_const _
    · filter_upwards [hd] with t htx
      refine Eventually.of_forall fun x => ENNReal.rpow_le_rpow ?_ hh.le
      simpa only [ofReal_norm] using
        (show ENNReal.ofReal ‖F t x‖ ≤ ENNReal.ofReal ‖D x‖ from ENNReal.ofReal_le_ofReal
          (by simpa only [Real.norm_eq_abs] using (htx x).trans (le_abs_self _)))
  simp only [lintegral_zero] at hc
  have he := hc.ennrpow_const (1 / h)
  rw [ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / h)] at he
  refine he.congr' (Eventually.of_forall fun t => ?_)
  change _ = eLpNorm (F t) (ENNReal.ofReal h) ν
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h0 ENNReal.ofReal_ne_top
    (hm t).aestronglyMeasurable, ENNReal.toReal_ofReal hh.le]

theorem secant_exp_zero (x : ℝ) :
    Tendsto (fun t => (Real.exp (t * x) - 1) / t) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
  have hd := ((hasDerivAt_id' (0 : ℝ)).mul_const x).exp
  have h := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE 0)
  simp only [zero_mul,Real.exp_zero,one_mul] at h
  exact h.congr' (Eventually.of_forall fun t => by simp [slope_def_field])

theorem secant_exp_bounds {t b : ℝ} (ht : 0 < t) (htb : t ≤ b) (x : ℝ) :
    x ≤ (Real.exp (t*x)-1)/t ∧ (Real.exp (t*x)-1)/t ≤ (Real.exp (b*x)-1)/b := by
  have hb := ht.trans_le htb
  refine ⟨(le_div_iff₀ ht).mpr (by linarith [Real.add_one_le_exp (t*x)]), ?_⟩
  have hc := convexOn_exp.2 (Set.mem_univ (b*x)) (Set.mem_univ 0)
    (div_pos ht hb).le (sub_nonneg.mpr ((div_le_one hb).mpr htb))
    (show t/b + (1-t/b) = 1 by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at hc
  rw [show t/b*(b*x) = t*x by field_simp] at hc
  field_simp at hc ⊢
  nlinarith

end
end DirectedPolymer.Internal.DisorderMoments.Proofs
