module

public import DirectedPolymer.ReferenceWalkEstimates.Proofs.CollisionSummability
public import DirectedPolymer.ReferenceWalkEstimates.Proofs.HeatKernelUpper
import Mathlib.Tactic.NormNum

/-! Weighted collision sums and the resulting Green-function criteria.
The uniform endpoint bound is proved in HeatKernelUpper and is discharged here;
no such estimate is assumed by any author-approved theorem. -/
set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.ReferenceWalkEstimates
public section

theorem collisionProbability_rpow_summable : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (r : ℕ) (q : ℝ),
  r ≤ stepDistributionSupportAffineDimension p →
  q < (r : ℝ) / 2 - 1 →
  Summable (fun n : ℕ+ =>
    Real.rpow (n : ℝ) q *
      (referenceWalkCollisionProbability p (n : ℕ)).toReal)
) := by
  intro d p r q hr hq
  obtain ⟨C, hC, h⟩ := transitionProbability_upper p r hr
  apply collisionWeighted_summable_of_endpoint_bound p r q C hC ?_ hq
  intro n z
  have hn := h 0 (n : ℕ) (Nat.zero_le _) n.pos 0 z
  simpa only [transition_eq_endpointProbability, Nat.sub_zero, sub_zero] using hn

theorem collisionGreen_lt_top : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)),
  3 ≤ stepDistributionSupportAffineDimension p →
  referenceWalkCollisionGreenFunction p < ⊤
) := by
  intro d p hd
  apply collisionGreen_lt_top_of_summable p
  have hs := collisionProbability_rpow_summable p 3 0 hd (by norm_num)
  simpa only [Real.rpow_eq_pow, Real.rpow_zero, one_mul] using hs

theorem collisionProbability_first_moment_summable : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)),
  5 ≤ stepDistributionSupportAffineDimension p →
  Summable (fun n : ℕ+ => (n : ℝ) *
    (referenceWalkCollisionProbability p (n : ℕ)).toReal)
) := by
  intro d p hd
  have hs := collisionProbability_rpow_summable p 5 1 hd (by norm_num)
  simpa only [Real.rpow_eq_pow, Real.rpow_one] using hs


end
end DirectedPolymer.Internal.ReferenceWalkEstimates
