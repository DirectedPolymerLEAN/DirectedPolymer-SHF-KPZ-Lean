module

public import DirectedPolymer.EnvironmentTilts.Proofs.LocalCumulants.NearZero
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The order-one Taylor estimate used in the earlier full-path overlap proof in
`LowTemperature/CumulantBounds.lean`, retaining the actual first derivative
instead of assuming mean zero. This proves an upper quadratic remainder for
signed arguments. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace DirectedPolymer.Internal.EnvironmentTilts.LocalCumulants
public section

theorem cgf_le_linear_add_sq_of_second_deriv_le (ν : Measure ℝ)
    [IsProbabilityMeasure ν] {r B t : ℝ}
    (hdom : Ioo (-r) r ⊆ interior (integrableExpSet id ν))
    (hbound : ∀ u ∈ Ioo (-r) r, iteratedDeriv 2 (cgf id ν) u ≤ 2 * B)
    (ht : |t| < r) :
    cgf id ν t ≤ deriv (cgf id ν) 0 * t + B * t ^ 2 := by
  by_cases ht0 : t = 0
  · rw [ht0, cgf_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  have hr : 0 < r := (abs_nonneg t).trans_lt ht
  have hzero : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  have hseg : uIcc 0 t ⊆ Ioo (-r) r := by
    intro u hu
    rcases mem_uIcc.mp hu with hu | hu
    · exact ⟨(neg_lt_zero.mpr hr).trans_le hu.1,
        hu.2.trans_lt (le_abs_self t |>.trans_lt ht)⟩
    · exact ⟨(neg_lt_of_abs_lt ht).trans_le hu.1, hu.2.trans_lt hr⟩
  have huniq : UniqueDiffOn ℝ (uIcc 0 t) := uniqueDiffOn_uIcc (Ne.symm ht0)
  have hd0 : derivWithin (cgf id ν) (uIcc 0 t) 0 = deriv (cgf id ν) 0 :=
    (analyticAt_cgf (hdom hzero)).differentiableAt.derivWithin
      (huniq 0 left_mem_uIcc)
  have hcont : ContDiffOn ℝ 2 (cgf id ν) (uIcc 0 t) :=
    ((analyticOn_cgf (X := id) (μ := ν)).mono (hseg.trans hdom)).contDiffOn huniq
  obtain ⟨u, hu, heq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := cgf id ν) (n := 1) (x₀ := 0) (x := t) (Ne.symm ht0) hcont
  have htaylor : taylorWithinEval (cgf id ν) 1 (uIcc 0 t) 0 t =
      deriv (cgf id ν) 0 * t := by
    rw [taylorWithinEval_succ]
    simp only [zero_add, taylor_within_zero_eval,
      iteratedDerivWithin_one, hd0, cgf_zero, Nat.factorial_zero, Nat.cast_one,
      Nat.cast_zero, one_mul, inv_one, sub_zero, pow_one, smul_eq_mul]
    exact mul_comm t (deriv (cgf id ν) 0)
  rw [htaylor] at heq
  norm_num at heq
  have hrem : cgf id ν t - deriv (cgf id ν) 0 * t ≤ B * t ^ 2 := by
    rw [heq]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    exact (mul_le_mul_of_nonneg_right (hbound u (hseg (uIoo_subset_uIcc_self hu)))
      (sq_nonneg t)).trans_eq (by ring)
  linarith only [hrem]

theorem exists_near_zero_linear_quadratic_bound (ν : Measure ℝ)
    [IsProbabilityMeasure ν]
    (hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ => Real.exp (a * |x|)) ν) :
    ∃ r B : ℝ, 0 < r ∧ 0 < B ∧ ∀ t : ℝ, |t| < r →
      Integrable (fun x : ℝ => Real.exp (t * x)) ν ∧
        cgf id ν t ≤ deriv (cgf id ν) 0 * t + B * t ^ 2 := by
  obtain ⟨r, B, hr, hB, hlocal⟩ :=
    exists_near_zero_second_derivative_upper_bound ν hexp
  refine ⟨r, B, hr, hB, fun t ht => ?_⟩
  have hi : t ∈ integrableExpSet id ν := interior_subset (hlocal t ht).1
  refine ⟨hi, ?_⟩
  exact cgf_le_linear_add_sq_of_second_deriv_le ν
    (fun u hu => (hlocal u (abs_lt.mpr hu)).1)
    (fun u hu => (hlocal u (abs_lt.mpr hu)).2) ht

end
end DirectedPolymer.Internal.EnvironmentTilts.LocalCumulants
