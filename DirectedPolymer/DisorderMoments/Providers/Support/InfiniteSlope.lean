module

public import DirectedPolymer.CollisionSecondMoments
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Independence.Integration

public import DirectedPolymer.DisorderMoments.Providers.Support.SlopeVariance
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology RealInnerProductSpace BoundedContinuousFunction
universe uι u v uα uγ
namespace DirectedPolymer.Internal.DisorderMoments.Proofs
public section


theorem infinite_slope_variance {ν : Measure ℝ} [IsProbabilityMeasure ν] {b : ℝ} (hb : 0 < b)
    (hB : Integrable (fun x : ℝ => Real.exp (b*x)) ν) (h2 : ¬ MemLp id 2 ν) :
    let U := fun t x : ℝ => (Real.exp (t*x)-1)/t
    Tendsto (fun t => Var[U t;ν]) (𝓝[>] 0) atTop ∧
    ∀ x, Tendsto (fun t => (U t x - ∫ y, U t y ∂ν) / Real.sqrt (Var[U t;ν])) (𝓝[>] 0) (𝓝 0) := by
  intro U
  let d := fun t => Real.sqrt (∫ x, U t x ^ 2 ∂ν)
  have hI := slope_L2_eventually hb hB
  have h0 : Tendsto (fun t => ∫⁻ x, ‖U t x‖ₑ ^ (2:ℝ) ∂ν) (𝓝[>] 0) (𝓝 ⊤) :=
    fatou_at_infinity (by norm_num) (fun t => by dsimp [U]; fun_prop)
      measurable_id (by simpa using h2) (Eventually.of_forall secant_exp_zero)
  have hR : Tendsto (fun t => ∫ x, U t x ^ 2 ∂ν) (𝓝[>] 0) atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [hI,h0.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := max a 0)))]
      with t ht hgt
    have eq := pow_enorm_integral (ν := ν) (F := U t) (by norm_num : (0:ℝ)<2)
      (by dsimp [U]; fun_prop) (by simpa using ht)
    simp only [Real.rpow_two, sq_abs] at eq
    rw [eq] at hgt
    exact (le_max_left _ _).trans (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (le_max_right a 0) |>.mp hgt).le
  have hd : Tendsto d (𝓝[>] 0) atTop := Real.tendsto_sqrt_atTop.comp hR
  let Y := fun t x => U t x / d t
  have hy : ∀ x, Tendsto (fun t => Y t x) (𝓝[>] 0) (𝓝 0) :=
    fun x => (secant_exp_zero x).div_atTop hd
  have hm : ∀ t, Measurable (Y t) := fun t => by dsimp only [Y,U]; fun_prop
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), MemLp (Y t) (ENNReal.ofReal 2) ν ∧
      (∫ x, |Y t x| ^ (2:ℝ) ∂ν) = 1 ∧ 0 < d t ∧ d t ^ 2 = ∫ x, U t x ^ 2 ∂ν := by
    filter_upwards [hI,hR.eventually (eventually_gt_atTop 0)] with t hi ht
    have hd0 : 0 < d t := Real.sqrt_pos_of_pos ht
    have hds : d t ^ 2 = ∫ x, U t x ^ 2 ∂ν := Real.sq_sqrt ht.le
    refine ⟨?_,?_,hd0,hds⟩
    · norm_num
      simp only [Y,div_eq_inv_mul]
      exact hi.const_mul _
    · simp only [Y,Real.rpow_two,sq_abs,div_pow]
      rw [integral_div,hds,div_self ht.ne']
  have ha : Tendsto (fun t => (∫ x, U t x ∂ν) / d t) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [hev,small_lower_moment (ν := ν) hm hy (by norm_num : (0:ℝ)<1)
      (by norm_num : (1:ℝ)<2) (by positivity : 0 < ε/3)] with t h ht
    have hle := ht h.1
    rw [h.2.1] at hle
    simp only [Real.rpow_one] at hle
    rw [Real.dist_eq,sub_zero,← integral_div]
    have hh := norm_integral_le_integral_norm (μ := ν) (Y t)
    simp only [Real.norm_eq_abs] at hh
    exact lt_of_le_of_lt hh (by linarith)
  let c := fun t => 1 - ((∫ x, U t x ∂ν) / d t) ^ 2
  have hc : Tendsto c (𝓝[>] 0) (𝓝 1) := by simpa [c] using (ha.pow 2).const_sub 1
  have heq : ∀ᶠ t in 𝓝[>] (0:ℝ), Var[U t;ν] = d t ^ 2 * c t := by
    filter_upwards [hev,hI] with t h ht
    have hd0 := h.2.2.1
    rw [variance_eq_sub (show MemLp (U t) 2 ν from ht)]
    simp only [Pi.pow_apply,c]
    rw [← h.2.2.2]
    field_simp
  constructor
  · have hl := hR.atTop_mul_const (by norm_num : (0:ℝ)<1/2)
    apply tendsto_atTop_mono' _ _ hl
    filter_upwards [hev,heq,hc.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1))]
      with t h ht ht'
    rw [ht,← h.2.2.2]
    exact mul_le_mul_of_nonneg_left ht'.le (sq_nonneg _)
  · intro x
    have hl := ((hy x).sub ha).div hc.sqrt (by simp)
    rw [sub_zero,zero_div] at hl
    apply hl.congr'
    filter_upwards [heq,hev] with t h ht
    simp only [Y, Pi.div_apply]
    rw [h,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht.2.2.1.le,← sub_div,div_div]

end
end DirectedPolymer.Internal.DisorderMoments.Proofs
