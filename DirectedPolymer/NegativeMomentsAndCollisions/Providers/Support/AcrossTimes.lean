module
import Mathlib.Tactic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.NegativeMomentsAndCollisions.Proofs
public section

lemma threshold_lower {b K t : ℝ} (hb : 0 < b) (hK : 0 < K) (ht : 1 ≤ t) :
    K * (t * (t + 1)) ≤ Real.exp (b * ((2 + K / Real.log 2) / b * Real.log (t + 1))) := by
  have htwo := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have htp : 0 < t + 1 := by linarith
  have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show 2 ≤ t+1 by linarith)
  have hk : Real.log K ≤ K / Real.log 2 * Real.log (t+1) := by
    have h := mul_le_mul_of_nonneg_left hlog (div_pos hK htwo).le
    rw [div_mul_cancel₀ K htwo.ne'] at h
    exact le_trans (by linarith [Real.log_le_sub_one_of_pos hK]) h
  have he := Real.exp_le_exp.mpr hk
  rw [Real.exp_log hK] at he
  rw [← mul_assoc b, mul_div_cancel₀ _ hb.ne', add_mul, Real.exp_add, mul_comm (Real.exp (2 * _)), two_mul,
    Real.exp_add, Real.exp_log htp]
  exact mul_le_mul he (mul_le_mul_of_nonneg_right (by linarith) htp.le)
    (mul_nonneg (by linarith) htp.le) (Real.exp_pos _).le

lemma one_time {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {b K t : ℝ} (hb : 0 < b) (hK : 0 < K) (ht : 1 ≤ t) (v : ℝ) (R : Ω → ℝ)
    (hi : Integrable (fun z => Real.exp (b*t*R z)) P)
    (hint : (∫ z, Real.exp (b*t*R z) ∂P) ≤ K) :
    P {z | (2 + K / Real.log 2) / b * Real.log (t+1) + v ≤ t * R z} ≤
      ENNReal.ofReal (Real.exp (-b*v) * (1/t - 1/(t+1))) := by
  let a := (2 + K / Real.log 2) / b * Real.log (t+1)
  let f := fun z => Real.exp (b*t*R z)
  have hsub : {z | a + v ≤ t * R z} ⊆ {z | Real.exp (b*(a+v)) ≤ f z} := by
    intro z hz
    apply Real.exp_le_exp.mpr
    rw [mul_assoc b t]
    exact mul_le_mul_of_nonneg_left hz hb.le
  refine (measure_mono hsub).trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_mul_le_mul_left _ (Real.exp_pos (b*(a+v)))
  refine (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P fun z => (Real.exp_pos _).le) hi _).trans (hint.trans ?_)
  have ht' : 0 < t := by linarith
  have ht1 : 0 < t+1 := by linarith
  have he : Real.exp (b*(a+v)) * Real.exp (-b*v) = Real.exp (b*a) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← mul_assoc, he, show (1/t - 1/(t+1)) = 1/(t*(t+1)) by field_simp; ring,
    ← mul_div_assoc, mul_one, le_div_iff₀ (mul_pos ht' ht1)]
  exact threshold_lower hb hK ht

lemma sum_over_times (v : ℝ) :
    (∑' n : ℕ, ENNReal.ofReal (Real.exp v *
      (1/((n:ℝ)+1) - 1/(((n:ℝ)+1)+1)))) ≤ ENNReal.ofReal (Real.exp v) := by
  apply ENNReal.tsum_le_of_sum_range_le
  intro n
  suffices (∑ i ∈ Finset.range n, ENNReal.ofReal (Real.exp v *
      (1/((i:ℝ)+1) - 1/(((i:ℝ)+1)+1)))) =
      ENNReal.ofReal (Real.exp v * (1-1/((n:ℝ)+1))) by
    rw [this]
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_of_le_one_right (Real.exp_pos _).le (sub_le_self _ (by positivity))
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 1 / ((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    have h' : 1 / (((n:ℝ)+1)+1) ≤ 1 / ((n:ℝ)+1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [Finset.sum_range_succ, ih, ← ENNReal.ofReal_add
      (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr h))
      (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr h')), Nat.cast_succ]
    congr 1
    ring

end
end DirectedPolymer.Internal.NegativeMomentsAndCollisions.Proofs
