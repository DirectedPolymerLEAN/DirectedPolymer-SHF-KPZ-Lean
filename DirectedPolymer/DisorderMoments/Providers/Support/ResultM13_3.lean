module

public import DirectedPolymer.CollisionSecondMoments
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Independence.Integration

public import DirectedPolymer.DisorderMoments.Providers.Support.ExponentialSlope
public import DirectedPolymer.DisorderMoments.Providers.Support.ResultM13_1
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology RealInnerProductSpace BoundedContinuousFunction
universe uι u v uα uγ
namespace DirectedPolymer.Internal.DisorderMoments.Proofs
public section


theorem M13_3 : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (h : ℝ) (hh : 1 ≤ h) (ht : Integrable (fun r : ℝ => (max (-r) 0) ^ h) ν)
  {ι : Type v} {l : Filter ι} (β : ι → ℝ) (hβ : Tendsto β l (𝓝[>] (0 : ℝ)))
  (hExp : ∀ i, Integrable (fun r : ℝ => Real.exp (β i * r)) ν),
  let ξ := fun i r => (normalizedDisorderWeight ν (β i) (hExp i) r).val - 1
  let μ := ∫ r, r ∂ν
  (∀ᶠ i in l, MemLp (ξ i) (ENNReal.ofReal h) ν) ∧
  Tendsto (fun i => cgf id ν (β i) / β i) l (𝓝 μ) ∧
  (∀ᵐ r ∂ν, Tendsto (fun i => ξ i r / β i) l (𝓝 (r - μ))) ∧
  Tendsto (fun i => eLpNorm (fun r => ξ i r / β i - (r - μ))
    (ENNReal.ofReal h) ν) l (𝓝 0)
) := by
  intro ν hν h hh ht ι l β hβ hExp ξ μ
  rcases l.eq_or_neBot with hbot | hn
  · subst l
    simp [Tendsto]
  have hbpos : ∀ᶠ i in l, 0 < β i := hβ.eventually self_mem_nhdsWithin
  obtain ⟨j,hj⟩ := hbpos.exists
  have hh' : 0 < h := by linarith
  obtain ⟨D,hD,hx,hd⟩ := slope_dominator hh' ht hj (hExp j)
  have hder := right_derivative_mgf hh ht hj (hExp j)
  have hmg : Tendsto (mgf id ν) (𝓝[>] 0) (𝓝 1) := by
    simpa only [mgf_zero] using hder.continuousWithinAt.tendsto
  have hq : Tendsto (fun t => (mgf id ν t - 1) / t) (𝓝[>] 0) (𝓝 μ) := by
    apply ((hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Set.Ioi 0)).mp hder).congr'
    exact Eventually.of_forall fun t => by simp [slope_def_field]
  have hc : Tendsto (fun t => cgf id ν t / t) (𝓝[>] 0) (𝓝 μ) := by
    have hl := hder.log (by simp)
    rw [mgf_zero, div_one] at hl
    apply ((hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Set.Ioi 0)).mp hl).congr'
    exact Eventually.of_forall fun t => by simp [slope_def_field,cgf]
  let F := fun t x => (Real.exp (t*x - cgf id ν t) - 1)/t
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x,
      F t x = ((Real.exp (t*x)-1)/t - (mgf id ν t - 1)/t) / mgf id ν t := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds hj)] with t ht' htj x
    have hi : Integrable (fun x : ℝ => Real.exp (t*x)) ν :=
      integrable_exp_mul_of_nonneg_of_le (X := id) (hExp j) (le_of_lt ht') (le_of_lt htj)
    have hp : 0 < mgf id ν t := mgf_pos hi
    have h0 : 0 < t := ht'
    unfold F
    rw [Real.exp_sub, exp_cgf (X := id) hi]
    field_simp
    ring
  have hf : ∀ x, Tendsto (fun t => F t x) (𝓝[>] 0) (𝓝 (x - μ)) := by
    intro x
    have hs := ((secant_exp_zero x).sub hq).div hmg one_ne_zero
    rw [div_one] at hs
    exact hs.congr' (he.mono fun t he' => (he' x).symm)
  refine ⟨?_,hc.comp hβ,Eventually.of_forall fun x => (hf x).comp hβ,?_⟩
  · have hs : Tendsto (fun i => h * β i) l (𝓝 (0 : ℝ)) := by
      simpa using (hβ.mono_right nhdsWithin_le_nhds).const_mul h
    filter_upwards [hbpos,hs.eventually (gt_mem_nhds hj)] with i hi hij
    exact ((M13_1 ν (β i) (hExp i) h).2.2 hh').mpr
      ((M13_1 ν (β i) (hExp i) h).1.mpr
      (integrable_exp_mul_of_nonneg_of_le (X := id) (hExp j) (mul_pos hh' hi).le (le_of_lt hij)))
  · have hC : MemLp (fun _ : ℝ => 3*|μ|+2) (ENNReal.ofReal h) ν := memLp_const _
    have hhD := (hD.const_mul 3).add hC
    have hlim : Tendsto (fun t => eLpNorm (fun x => F t x - (x - μ))
        (ENNReal.ofReal h) ν) (𝓝[>] 0) (𝓝 0) := by
      apply dominate_zero hh' (fun t => by dsimp only [F]; fun_prop) _ hhD
      · filter_upwards [hd, he, hmg.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
          hq.abs.eventually (gt_mem_nhds (lt_add_one |μ|))] with t htD het hmg' hq' x
        have hg : (1:ℝ)/2 < mgf id ν t := hmg'
        have hq'' : |(mgf id ν t - 1)/t| < |μ|+1 := hq'
        have hft : |F t x| ≤ 2*(D x + |μ|+1) := by
          rw [het, abs_div, abs_of_pos (by linarith : 0 < mgf id ν t), div_le_iff₀ (by linarith)]
          have hp := (abs_nonneg x).trans (hx x)
          have ht1 := htD x
          have hlt := abs_sub ((Real.exp (t*x)-1)/t) ((mgf id ν t - 1)/t)
          nlinarith [abs_nonneg μ, mul_nonneg (by linarith [abs_nonneg μ] : 0 ≤ D x + |μ|+1)
            (by linarith : 0 ≤ mgf id ν t - 1/2)]
        simp only [Pi.add_apply]
        linarith [abs_sub (F t x) (x-μ),abs_sub x μ,hx x]
      · intro x
        simpa only [sub_self] using (hf x).sub_const (x-μ)
    exact hlim.comp hβ

end
end DirectedPolymer.Internal.DisorderMoments.Proofs
