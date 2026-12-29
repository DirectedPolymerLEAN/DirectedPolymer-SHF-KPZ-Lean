module

public import DirectedPolymer.FiniteVolume.ConditionalOverlap
public import DirectedPolymer.FiniteVolume.ExpectedIntervalOverlap
import DirectedPolymer.FiniteVolume.Identities.Concatenation
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

/-! Countable probability sums used by the interval overlap identities.
The finite-sum arguments in Path Overlap's `Internal/FinitePolymerOverlap.lean`
informed these proofs; summability and the arbitrary-PMF extension are proved here.
-/

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.GibbsOverlap
public section

theorem pmf_real_summable {α : Type*} (q : PMF α) :
    Summable (fun s => (q s).toReal) := ENNReal.summable_toReal q.tsum_coe_ne_top

theorem pmf_real_sum {α : Type*} (q : PMF α) : (∑' s, (q s).toReal) = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun s => q.apply_ne_top s), q.tsum_coe, ENNReal.toReal_one]

theorem pmf_real_bounds {α : Type*} (q : PMF α) (s : α) :
    0 ≤ (q s).toReal ∧ (q s).toReal ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  rw [← pmf_real_sum q]
  exact (pmf_real_summable q).le_tsum s (fun _ _ => ENNReal.toReal_nonneg)

theorem bounded_expectation_summable {α : Type*} (q : PMF α) (f : α → ℝ)
    (hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1) : Summable (fun s => (q s).toReal * f s) := by
  apply (pmf_real_summable q).of_norm_bounded
  intro s
  rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (hf s).1)]
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hf s).2

theorem pmf_square_summable {α : Type*} (q : PMF α) :
    Summable (fun s => ((q s).toReal) ^ 2) := by
  simpa only [pow_two] using bounded_expectation_summable q (fun s => (q s).toReal)
    (pmf_real_bounds q)

theorem pmf_square_sum_bounds {α : Type*} (q : PMF α) :
    0 ≤ (∑' s, ((q s).toReal) ^ 2) ∧ (∑' s, ((q s).toReal) ^ 2) ≤ 1 := by
  refine ⟨tsum_nonneg (fun s => sq_nonneg _), ?_⟩
  rw [← pmf_real_sum q]
  apply (pmf_square_summable q).tsum_le_tsum (fun s => ?_) (pmf_real_summable q)
  rw [pow_two]
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg (pmf_real_bounds q s).2

theorem map_real_expectation {α β : Type*} (q : PMF α) (g : α → β)
    (h : β → ℝ) (hh : ∀ b, 0 ≤ h b) :
    (∑' a, (q a).toReal * h (g a)) = ∑' b, ((q.map g) b).toReal * h b := by
  classical
  have hgroup := DirectedPolymer.Internal.tsum_group_endpoint
    (fun a => q a) g (fun b => ENNReal.ofReal (h b))
  have heq : (∑' a, q a * ENNReal.ofReal (h (g a))) =
      ∑' b, (q.map g) b * ENNReal.ofReal (h b) := by
    simpa only [PMF.map_apply, eq_comm] using hgroup
  have ha (a : α) : q a * ENNReal.ofReal (h (g a)) ≠ ⊤ :=
    ENNReal.mul_ne_top (q.apply_ne_top a) ENNReal.ofReal_ne_top
  have hb (b : β) : (q.map g) b * ENNReal.ofReal (h b) ≠ ⊤ :=
    ENNReal.mul_ne_top ((q.map g).apply_ne_top b) ENNReal.ofReal_ne_top
  have H := congrArg ENNReal.toReal heq
  rw [ENNReal.tsum_toReal_eq ha, ENNReal.tsum_toReal_eq hb] at H
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hh _)] using H

theorem map_real_indicator {α β : Type*} [DecidableEq β] (q : PMF α) (g : α → β) (b : β) :
    (∑' a, (q a).toReal * (if b = g a then (1 : ℝ) else 0)) =
      ((q.map g) b).toReal := by
  have h := map_real_expectation q g (fun y => if b = y then (1 : ℝ) else 0)
    (fun y => by split_ifs <;> positivity)
  simpa only [mul_ite, mul_one, mul_zero, tsum_ite_eq', ite_eq_left rfl] using h

end
end DirectedPolymer.Internal.GibbsOverlap
