module

public import DirectedPolymer.CollisionSecondMoments
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.Probability.Independence.Integration

public import DirectedPolymer.DisorderMoments.Providers.Support.RawMoments
public import DirectedPolymer.CollisionSecondMoments.Variance
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology RealInnerProductSpace BoundedContinuousFunction
universe uι u v uα uγ
namespace DirectedPolymer.Internal.DisorderMoments.Proofs
public section


theorem normalize_slope {ν : Measure ℝ} [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 < t)
    (hI : Integrable (fun x : ℝ => Real.exp (t*x)) ν)
    {U : ℝ → ℝ} (hU : ∀ x, U x = (Real.exp (t*x)-1)/t) :
    let W := fun x => (normalizedDisorderWeight ν t hI x).val
    let s := normalizedDisorderWeightVariance ν t hI
    let m := mgf id ν t
    let a := ∫ x, U x ∂ν
    (∀ x, W x - 1 = t / m * (U x - a)) ∧
    s.toReal = (t / m)^2 * Var[U;ν] ∧
    s.toReal / t^2 = Var[U;ν] / m^2 ∧
    (∀ x, (W x - 1) / Real.sqrt s.toReal = (U x - a) / Real.sqrt (Var[U;ν])) := by
  intro W s m a
  have hm : 0 < m := mgf_pos hI
  have ha : a = (m-1)/t := by
    dsimp [a]
    simp_rw [hU]
    rw [integral_div,integral_sub hI (integrable_const _)]
    simp [m,mgf]
  have he : ∀ x, W x - 1 = t / m * (U x - a) := by
    intro x
    rw [hU, ha]
    dsimp only [W,normalizedDisorderWeight]
    rw [Real.exp_sub,exp_cgf (X := id) hI]
    change Real.exp (t*x) / m - 1 = _
    field_simp
    ring
  have hv : s.toReal = (t / m)^2 * Var[U;ν] := by
    have hmeas : Measurable U := by
      rw [funext hU]
      fun_prop
    have H : s.toReal = Var[W;ν] := by
      unfold s
      rw [DirectedPolymer.Internal.CollisionSecondMoments.weight_variance_eq_evariance]
      rfl
    rw [H,← variance_sub_const (DirectedPolymer.Internal.scalar_normalization ν t hI).2.1.1 1,
      funext he,variance_const_mul,variance_sub_const hmeas.aestronglyMeasurable]
  refine ⟨he,hv,?_,?_⟩
  · rw [hv]
    field_simp
  · intro x
    rw [he,hv,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (div_pos ht hm).le,
      mul_div_mul_left _ _ (div_pos ht hm).ne']

theorem slope_L2_eventually {ν : Measure ℝ} [IsProbabilityMeasure ν] {b : ℝ} (hb : 0 < b)
    (hB : Integrable (fun x : ℝ => Real.exp (b*x)) ν) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), MemLp (fun x : ℝ => (Real.exp (t*x)-1)/t) 2 ν := by
  simpa using slope_in_Lp hb hB (by norm_num : (0:ℝ)<2)

theorem finite_slope_variance {ν : Measure ℝ} [IsProbabilityMeasure ν] {b : ℝ} (hb : 0 < b)
    (hB : Integrable (fun x : ℝ => Real.exp (b*x)) ν) (h2 : MemLp id 2 ν) :
    Tendsto (fun t => Var[fun x => (Real.exp (t*x)-1)/t;ν]) (𝓝[>] 0) (𝓝 (Var[id;ν])) := by
  have hn : MemLp (fun x : ℝ => max (-x) 0) 2 ν := by
    refine h2.norm.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs,id_eq,abs_of_nonneg (le_max_right _ (0:ℝ))]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  have ht : Integrable (fun x : ℝ => (max (-x) 0) ^ (2:ℝ)) ν := by
    simpa using hn.integrable_sq
  obtain ⟨D,hD,_,hd⟩ := slope_dominator (by norm_num : (0:ℝ)<2) ht hb hB
  have hD' : MemLp D 2 ν := by simpa using hD
  let U := fun t x : ℝ => (Real.exp (t*x)-1)/t
  have h1 : Tendsto (fun t => ∫ x, U t x ∂ν) (𝓝[>] 0) (𝓝 (∫ x, x ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence D
      (Eventually.of_forall fun t => by unfold U; fun_prop) ?_ (hD'.integrable (by norm_num))
      (Eventually.of_forall secant_exp_zero)
    filter_upwards [hd] with t h
    exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact h x
  have hs : Tendsto (fun t => ∫ x, U t x ^ 2 ∂ν) (𝓝[>] 0) (𝓝 (∫ x, x^2 ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => D x ^ 2)
      (Eventually.of_forall fun t => by unfold U; fun_prop) ?_ hD'.integrable_sq
      (Eventually.of_forall fun x => (secant_exp_zero x).pow 2)
    filter_upwards [hd] with t h
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs (U t x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (h x) 2
  rw [variance_eq_sub h2]
  refine (hs.sub (h1.pow 2)).congr' ?_
  filter_upwards [slope_L2_eventually hb hB] with t hi
  rw [variance_eq_sub hi]
  rfl

end
end DirectedPolymer.Internal.DisorderMoments.Proofs
