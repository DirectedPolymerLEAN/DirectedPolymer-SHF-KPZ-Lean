module

public import DirectedPolymer.Donsker
public import DirectedPolymer.InvariancePrinciple
public import DirectedPolymer.InfiniteVolume
public import DirectedPolymer.MeanSquareConvergenceRate
public import DirectedPolymer.Frozen.RecurrentCollisions.C1
public import DirectedPolymer.CollisionSecondMoments
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Measure.Portmanteau

import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u
namespace DirectedPolymer.Internal.AlmostSureInvariance.Proofs
@[expose] public section

variable {d : ℕ+}

/-- The norm here is the maximum norm of an increment. -/
noncomputable def meshNorm (z : LatticeSite d) : ℝ := ‖fun i => (z i : ℝ)‖

/-- Quantitative form of the interpolation argument in
InvariancePrinciple.Providers.Support.Interpolation.path_difference. -/
lemma meshDistance (c : Fin d.val → ℝ) (m n : ℕ) (hm : m ≤ n) (hn : 0 < n)
    (b b' : ℕ → LatticeSite d) :
    dist (rescaledWalkPath c (fun j => Real.sqrt j) n b)
      (rescaledWalkPath c (fun j => Real.sqrt j) n (fun i => if i < m then b' i else b i)) ≤
      (∑ i ∈ Finset.range m, (meshNorm (b i) + meshNorm (b' i))) / Real.sqrt n := by
  have hpos : 0 < Real.sqrt n := by positivity
  have h0 : 0 ≤ (∑ i ∈ Finset.range m, (meshNorm (b i) + meshNorm (b' i))) / Real.sqrt n := by
    unfold meshNorm
    positivity
  apply (ContinuousMap.dist_le h0).mpr
  intro t
  apply (dist_pi_le_iff h0).mpr
  intro i
  let a := fun k : ℕ => min 1 (max 0 (t.val * (n : ℝ) - (k : ℝ)))
  simp only [rescaledWalkPath, ContinuousMap.coe_mk, Real.dist_eq, ← sub_div, abs_div,
    abs_of_pos hpos, ← Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ hpos.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← Finset.sum_subset (f := fun k : ℕ =>
      |a k * ((b k i : ℝ)-c i) - a k * (((if k < m then b' k else b k) i : ℝ) - c i)|)
    (Finset.range_mono hm) (by intro k _ hk; simp [show ¬ k < m from mt Finset.mem_range.mpr hk])]
  refine Finset.sum_le_sum fun k hk => ?_
  have hlow : 0 ≤ a k := le_min zero_le_one (le_max_left _ _)
  have hupp : a k ≤ 1 := min_le_left _ _
  rw [ite_eq_left (Finset.mem_range.mp hk),← mul_sub,sub_sub_sub_cancel_right, abs_mul,
      abs_of_nonneg hlow]
  apply (mul_le_of_le_one_left (abs_nonneg _) hupp).trans
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist (fun i => (b k i : ℝ)) (fun i => (b' k i : ℝ)) i).trans
    (dist_le_norm_add_norm _ _)

end
end DirectedPolymer.Internal.AlmostSureInvariance.Proofs
