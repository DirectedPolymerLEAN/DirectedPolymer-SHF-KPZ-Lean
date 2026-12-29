module
public import DirectedPolymer.RandomEnvironment.Proofs.Martingale
public import DirectedPolymer.CollisionSecondMoments.WalkRenewal
public import DirectedPolymer.MixedSecondMomentsAndOverlap.Proofs.TiltedMoment
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.OverlapAndDowncrossing.Proofs
public section

open CollisionSecondMoments

variable {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r}) (x : LatticeSite d)

@[expose] noncomputable def pairSum (f : ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ∑' s : PathIncrements d n, ∑' t : PathIncrements d n,
    incrementPolymerWeight p w 0 x s * incrementPolymerWeight p w 0 x t *
      f (pathCollisionLocalTime n s t)

theorem count_extends {n : ℕ} (s t : PathIncrements d n) (i j : PathIncrements d 1) :
    pathCollisionLocalTime n s t ≤ pathCollisionLocalTime (n+1) (Fin.append s i) (Fin.append t j) := by
  unfold pathCollisionLocalTime
  rw [Fin.sum_univ_add]
  refine le_add_right (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro k _
  simp only [pathPosition_eq_incrementPrefixSum, Nat.sub_zero, Fin.val_castAdd,
    incrementPrefixSum_append_left s i k.isLt, incrementPrefixSum_append_left t j k.isLt]

theorem step_mass (n : ℕ) (y : LatticeSite d) :
    pointToPlanePartitionFunction p w n (n+1) (Nat.le_succ _) y =
    ∑' s : PathIncrements d 1, incrementPolymerWeight p w n y s := by
  rw [pointToPlanePartitionFunction_eq_increment_sum]
  rw [show n+1-n = 1 by omega]

theorem pair_step (f : ℕ → ℝ≥0∞) (hf : Monotone f) (n : ℕ) :
    let Y (s : PathIncrements d n) :=
      pointToPlanePartitionFunction p w n (n+1) (Nat.le_succ _) (x + ∑ i, s i)
    (∑' s : PathIncrements d n, ∑' t : PathIncrements d n,
      (incrementPolymerWeight p w 0 x s * incrementPolymerWeight p w 0 x t *
        f (pathCollisionLocalTime n s t)) * (Y s * Y t)) ≤ pairSum p w x f (n+1) := by
  intro Y
  unfold pairSum
  rw [tsum_pair_append n 1]
  refine ENNReal.tsum_le_tsum fun s => ENNReal.tsum_le_tsum fun t => ?_
  simp only [Y,step_mass]
  rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  simp only [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ENNReal.tsum_le_tsum fun j => ?_
  rw [incrementPolymerWeight_append,incrementPolymerWeight_append,zero_add]
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (hf (count_extends s t i j)) _)
  ac_rfl

end
end DirectedPolymer.Internal.OverlapAndDowncrossing.Proofs
