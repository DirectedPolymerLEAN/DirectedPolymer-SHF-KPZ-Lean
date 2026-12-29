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


theorem slope_dominator {ν : Measure ℝ} [IsProbabilityMeasure ν] {h b : ℝ}
    (hh : 0 < h) (ht : Integrable (fun x : ℝ => (max (-x) 0) ^ h) ν)
    (hb : 0 < b) (hB : Integrable (fun x : ℝ => Real.exp (b*x)) ν) :
    ∃ D : ℝ → ℝ, MemLp D (ENNReal.ofReal h) ν ∧
      (∀ x, |x| ≤ D x) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, |(Real.exp (t*x)-1)/t| ≤ D x := by
  let u := b / h
  have hu : 0 < u := div_pos hb hh
  let g := fun x : ℝ => Real.exp (u*x)
  have hg : MemLp g (ENNReal.ofReal h) ν := by
    rw [realLp_iff (by dsimp [g]; fun_prop) hh]
    have e : (fun x => |g x| ^ h) = fun x => Real.exp (b*x) := by
      funext x
      unfold g u
      rw [abs_of_pos (Real.exp_pos _), ← Real.exp_mul]
      congr 1
      field_simp
    rwa [e]
  let K := fun x : ℝ => max (-x) 0
  have hk : MemLp K (ENNReal.ofReal h) ν := by
    rw [realLp_iff (by dsimp [K]; fun_prop) hh]
    simpa only [K, abs_of_nonneg (le_max_right _ (0 : ℝ))] using ht
  let D := fun x => K x + u⁻¹ * g x
  have hd : MemLp D (ENNReal.ofReal h) ν := hk.add (hg.const_mul _)
  have lb : ∀ x, -D x ≤ x := by
    intro x
    have hx : -x ≤ K x := le_max_left _ _
    have hp : 0 ≤ u⁻¹ * g x := mul_nonneg (by positivity) (Real.exp_pos _).le
    dsimp only [D]
    linarith
  have ub : ∀ x, (Real.exp (u*x)-1)/u ≤ D x := by
    intro x
    have hx : 0 ≤ K x := le_max_right _ _
    dsimp only [D, g]
    rw [div_eq_inv_mul]
    nlinarith [inv_pos.mpr hu]
  refine ⟨D, hd, fun x => abs_le.mpr ⟨lb x, (secant_exp_bounds hu le_rfl x).1.trans (ub x)⟩, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hu)] with t ht' htu x
  obtain ⟨hl,hr⟩ := secant_exp_bounds (show 0 < t from ht') (le_of_lt htu) x
  exact abs_le.mpr ⟨(lb x).trans hl, hr.trans (ub x)⟩

theorem right_derivative_mgf {ν : Measure ℝ} [IsProbabilityMeasure ν] {h b : ℝ}
    (hh : 1 ≤ h) (ht : Integrable (fun x : ℝ => (max (-x) 0) ^ h) ν)
    (hb : 0 < b) (hB : Integrable (fun x : ℝ => Real.exp (b*x)) ν) :
    HasDerivWithinAt (mgf id ν) (∫ x, x ∂ν) (Set.Ioi 0) 0 := by
  obtain ⟨D,hD,_,hd⟩ := slope_dominator (by linarith : 0 < h) ht hb hB
  have hi : Integrable D ν := hD.integrable (by exact_mod_cast ENNReal.one_le_ofReal.mpr hh)
  have hs : Tendsto (fun t => ∫ x, (Real.exp (t*x)-1)/t ∂ν) (𝓝[>] 0) (𝓝 (∫ x, x ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence D
      (Eventually.of_forall fun t => by fun_prop) ?_ hi (Eventually.of_forall secant_exp_zero)
    filter_upwards [hd] with t hdt
    exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hdt x
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  apply hs.congr'
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hb)] with t ht' htb
  have hI : Integrable (fun x : ℝ => Real.exp (t*x)) ν :=
    integrable_exp_mul_of_nonneg_of_le (X := id) hB (le_of_lt ht') (le_of_lt htb)
  rw [slope_def_field, mgf_zero, sub_zero, integral_div, integral_sub hI (integrable_const _)]
  simp [mgf]

end
end DirectedPolymer.Internal.DisorderMoments.Proofs
