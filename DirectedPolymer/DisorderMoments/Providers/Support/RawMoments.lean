module

public import DirectedPolymer.CollisionSecondMoments
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Independence.Integration

public import DirectedPolymer.DisorderMoments.Providers.Support.ExponentialSlope
public import DirectedPolymer.DisorderMoments.Providers.Support.MomentLimit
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


theorem right_raw {ν : Measure ℝ} [IsProbabilityMeasure ν] {b : ℝ} (hb : 0 < b)
    (hB : Integrable (fun x : ℝ => Real.exp (b*x)) ν) :
    Tendsto (mgf id ν) (𝓝[>] 0) (𝓝 1) ∧
    ∀ h : ℝ, 0 < h → ∀ᶠ t in 𝓝[>] (0:ℝ),
      Integrable (fun x : ℝ => Real.exp (t*x)) ν ∧
      MemLp (fun x : ℝ => Real.exp (t*x)) (ENNReal.ofReal h) ν ∧
      MemLp (fun x : ℝ => Real.exp (t*x - cgf id ν t)-1) (ENNReal.ofReal h) ν := by
  constructor
  · have hm : Tendsto (fun t => ∫ x : ℝ, Real.exp (t*x) ∂ν) (𝓝[>] 0) (𝓝 (∫ _x : ℝ, (1:ℝ) ∂ν)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun x => 1+Real.exp (b*x))
        (Eventually.of_forall fun t => by fun_prop) ?_ ((integrable_const _).add hB) ?_
      · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
          (gt_mem_nhds hb)] with t ht htb
        refine Eventually.of_forall fun x => ?_
        rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        rcases le_total x 0 with hx|hx
        · have := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht) hx)
          linarith [Real.exp_pos (b*x)]
        · have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_of_lt htb) hx)
          linarith
      · refine Eventually.of_forall fun x => ?_
        have hl : Tendsto (fun t => t*x) (𝓝[>] 0) (𝓝 (0*x)) :=
          (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).mul_const x
        simpa [Function.comp_def] using (Real.continuous_exp.tendsto (0*x)).comp hl
    simp only [integral_const,probReal_univ,one_smul] at hm
    exact hm.congr' (Eventually.of_forall fun t => by simp [mgf])
  · intro h hh
    have hl : Tendsto (fun t => h*t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul h
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds hb), hl.eventually (gt_mem_nhds hb)] with t ht ht' ht''
    have hi := integrable_exp_mul_of_nonneg_of_le (X := id) hB (le_of_lt ht) (le_of_lt ht')
    have hi' := integrable_exp_mul_of_nonneg_of_le (X := id) hB
      (mul_pos hh (show 0 < t from ht)).le (le_of_lt ht'')
    refine ⟨hi, ?_, ((M13_1 ν t hi h).2.2 hh).mpr ((M13_1 ν t hi h).1.mpr hi')⟩
    rw [realLp_iff (by fun_prop) hh]
    simp_rw [abs_of_pos (Real.exp_pos _), ← Real.exp_mul]
    convert hi' using 1
    funext x
    simp only [id_eq]
    congr 1
    ring

theorem second_moment_zero {ν : Measure ℝ} [IsProbabilityMeasure ν] {b : ℝ} (hb : 0 < b)
    (hB : Integrable (fun x : ℝ => Real.exp (b*x)) ν) :
    Tendsto (fun t => ∫⁻ x, ENNReal.ofReal ((Real.exp (t*x-cgf id ν t) - 1)^2) ∂ν)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hm,_⟩ := right_raw hb hB
  have h2 : Tendsto (fun t => 2*t) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul 2
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos (by norm_num) ht
  have hc : Tendsto (cgf id ν) (𝓝[>] 0) (𝓝 0) := by
    have hl := hm.log one_ne_zero
    rw [Real.log_one] at hl
    exact hl.congr' (Eventually.of_forall fun t => by simp [cgf])
  have hx := (hc.comp h2).sub (hc.const_mul 2)
  rw [mul_zero,sub_zero] at hx
  have hl := ENNReal.tendsto_ofReal (((Real.continuous_exp.tendsto 0).comp hx).sub_const 1)
  rw [Real.exp_zero,sub_self,ENNReal.ofReal_zero] at hl
  apply hl.congr'
  filter_upwards [(right_raw hb hB).2 2 (by norm_num),
    h2.eventually ((right_raw hb hB).2 2 (by norm_num))] with t h1 ht
  exact ((normalizedDisorderWeight_second_moment_and_variance ν t h1.1).2.2 ht.1).symm

theorem slope_in_Lp {ν : Measure ℝ} [IsProbabilityMeasure ν] {b : ℝ} (hb : 0 < b)
    (hB : Integrable (fun x : ℝ => Real.exp (b*x)) ν) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), MemLp (fun x : ℝ => (Real.exp (t*x)-1)/t) (ENNReal.ofReal p) ν := by
  filter_upwards [(right_raw hb hB).2 p hp] with t ht
  simp_rw [div_eq_inv_mul]
  exact (ht.2.1.sub (memLp_const (1:ℝ))).const_mul _

end
end DirectedPolymer.Internal.DisorderMoments.Proofs
