module
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import DirectedPolymer.RandomEnvironment.MartingaleLimitProofs.Convergence
import Mathlib.Tactic
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FreeEnergyAndL2
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.NegativeMoments.Proofs
public section

lemma convex_inverse {r : ℝ} (hr : 0 < r) :
    ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ => x ^ (-r)) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz := (convex_Ioi (0 : ℝ)) hx hy ha hb hab
  have hl := strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hab
  dsimp only [Set.mem_Ioi, smul_eq_mul] at hx hy hz hl ⊢
  rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy, Real.rpow_def_of_pos hz]
  refine le_trans (Real.exp_le_exp.mpr ?_) (convexOn_exp.2
    (Set.mem_univ (Real.log x * -r)) (Set.mem_univ (Real.log y * -r)) ha hb hab)
  simp only [smul_eq_mul]
  nlinarith [mul_le_mul_of_nonpos_right hl (neg_nonpos.mpr hr.le)]

lemma inv_pow_anti {r : ℝ} (hr : 0 < r) {x y : ℝ≥0∞} (h : x ≤ y) :
    y ^ (-r) ≤ x ^ (-r) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow h hr.le)

lemma shift_convex {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => (x + c) ^ (-r)) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  have he : a • x + b • y + c = a • (x+c) + b • (y+c) := by
    simp only [smul_eq_mul]
    linear_combination -c * hab
  dsimp only
  rw [he]
  exact (convex_inverse hr).2 (show x+c ∈ Set.Ioi (0:ℝ) from by exact add_pos_of_nonneg_of_pos hx hc)
    (show y+c ∈ Set.Ioi (0:ℝ) from by exact add_pos_of_nonneg_of_pos hy hc) ha hb hab

end
end DirectedPolymer.Internal.NegativeMoments.Proofs
