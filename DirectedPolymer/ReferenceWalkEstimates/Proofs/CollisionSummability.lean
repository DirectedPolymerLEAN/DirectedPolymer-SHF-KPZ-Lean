module

public import DirectedPolymer.ReferenceWalkEstimates.Proofs.WalkIdentities
public import DirectedPolymer.ReferenceWalk.StepDistributionSupportAffineDimension
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Comparison of collision probabilities with a uniform transition probability bound.
The analytic comparison uses Mathlib's p-series test at the pinned version.
The main transition probability estimate is proved separately; it is not a
hypothesis in any author-approved theorem.
-/
set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.ReferenceWalkEstimates
public section

theorem collisionWeighted_summable_of_endpoint_bound {d : ℕ+}
    (p : PMF (LatticeSite d)) (r : ℕ) (q C : ℝ) (hC : 0 < C)
    (hbound : ∀ (n : ℕ+) (z : LatticeSite d),
      endpointProbability p (n : ℕ) z ≤
        ENNReal.ofReal (C * Real.rpow (n : ℝ) (-(r : ℝ) / 2)))
    (hq : q < (r : ℝ) / 2 - 1) :
    Summable (fun n : ℕ+ => Real.rpow (n : ℝ) q *
      (referenceWalkCollisionProbability p (n : ℕ)).toReal) := by
  have hs : Summable (fun n : ℕ =>
      C * Real.rpow (n : ℝ) (q + (-(r : ℝ) / 2))) :=
    Summable.mul_left C (Real.summable_nat_rpow.mpr (by linarith only [hq]))
  have hs' : Summable (fun n : ℕ+ =>
      C * Real.rpow (n : ℝ) (q + (-(r : ℝ) / 2))) :=
    hs.comp_injective PNat.coe_injective
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg (Real.rpow_nonneg (by positivity) _) ENNReal.toReal_nonneg) ?_ hs'
  intro n
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hcv := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (collisionProbability_le_of_endpoint_le p (n : ℕ) _ (hbound n))
  have hnonneg : 0 ≤ C * Real.rpow (n : ℝ) (-(r : ℝ) / 2) :=
    mul_nonneg hC.le (Real.rpow_nonneg hn.le _)
  have hreal : (referenceWalkCollisionProbability p (n : ℕ)).toReal ≤
      C * Real.rpow (n : ℝ) (-(r : ℝ) / 2) :=
    hcv.trans_eq (ENNReal.toReal_ofReal hnonneg)
  calc
    _ ≤ Real.rpow (n : ℝ) q *
        (C * Real.rpow (n : ℝ) (-(r : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left hreal (Real.rpow_nonneg hn.le q)
    _ = C * Real.rpow (n : ℝ) (q + (-(r : ℝ) / 2)) := by
      simp only [Real.rpow_eq_pow, Real.rpow_add hn]
      ring

theorem collisionGreen_lt_top_of_summable {d : ℕ+}
    (p : PMF (LatticeSite d))
    (hs : Summable (fun n : ℕ+ => (referenceWalkCollisionProbability p (n : ℕ)).toReal)) :
    referenceWalkCollisionGreenFunction p < ⊤ := by
  unfold referenceWalkCollisionGreenFunction
  calc
    _ = ∑' n : ℕ+, ENNReal.ofReal
        (referenceWalkCollisionProbability p (n : ℕ)).toReal := by
      apply tsum_congr
      intro n
      exact (ENNReal.ofReal_toReal
        (ne_of_lt ((collisionProbability_le_one p (n : ℕ)).trans_lt (by simp)))).symm
    _ < ⊤ := hs.tsum_ofReal_lt_top

end
end DirectedPolymer.Internal.ReferenceWalkEstimates
