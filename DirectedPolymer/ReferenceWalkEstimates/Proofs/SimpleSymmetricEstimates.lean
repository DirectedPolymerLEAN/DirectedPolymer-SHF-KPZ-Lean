module

public import DirectedPolymer.ReferenceWalkEstimates.Proofs.CollisionEstimates
public import DirectedPolymer.ReferenceWalkEstimates.Proofs.WalkIdentitiesConvolution
import Mathlib.Tactic.NormNum

/-! The five approved simple symmetric statements follow from the general results
and the proved full affine dimension of the simple symmetric support. -/
set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.ReferenceWalkEstimates
public section

theorem simpleSymmetric_collision_return : (
∀ (d : ℕ+) (n : ℕ),
  referenceWalkCollisionProbability (simpleSymmetricStepDistribution d) n =
    referenceWalkTransitionProbability (simpleSymmetricStepDistribution d)
      0 (2 * n) (Nat.zero_le (2 * n)) 0 0
) := by
  intro d n
  exact collision_eq_return_of_symmetric (simpleSymmetricStepDistribution d)
    (simpleSymmetric_neg d) n

theorem simpleSymmetric_transition_upper : (
∀ (d : ℕ+), ∃ C : ℝ, 0 < C ∧
  ∀ (m n : ℕ) (hmn : m ≤ n), m < n →
    ∀ (x y : LatticeSite d),
      referenceWalkTransitionProbability (simpleSymmetricStepDistribution d)
        m n hmn x y ≤
          ENNReal.ofReal
            (C * Real.rpow ((n - m : ℕ) : ℝ) (-((d : ℕ) : ℝ) / 2))
) := by
  intro d
  exact transitionProbability_upper (simpleSymmetricStepDistribution d) (d : ℕ)
    (by rw [simpleSymmetric_support_affine_dimension])

theorem simpleSymmetric_collision_rpow_summable : (
∀ (d : ℕ+) (q : ℝ), q < ((d : ℕ) : ℝ) / 2 - 1 →
  Summable (fun n : ℕ+ =>
    Real.rpow ((n : ℕ) : ℝ) q *
      (referenceWalkCollisionProbability (simpleSymmetricStepDistribution d)
        (n : ℕ)).toReal)
) := by
  intro d q hq
  exact collisionProbability_rpow_summable (simpleSymmetricStepDistribution d) (d : ℕ) q
    (by rw [simpleSymmetric_support_affine_dimension]) hq

theorem simpleSymmetric_collisionGreen_lt_top : (
∀ (d : ℕ+), 3 ≤ (d : ℕ) →
  referenceWalkCollisionGreenFunction (simpleSymmetricStepDistribution d) < ⊤
) := by
  intro d hd
  exact collisionGreen_lt_top (simpleSymmetricStepDistribution d)
    (by rwa [simpleSymmetric_support_affine_dimension])

theorem simpleSymmetric_collision_first_moment_summable : (
∀ (d : ℕ+), 5 ≤ (d : ℕ) →
  Summable (fun n : ℕ+ => (n : ℝ) *
    (referenceWalkCollisionProbability (simpleSymmetricStepDistribution d)
      (n : ℕ)).toReal)
) := by
  intro d hd
  exact collisionProbability_first_moment_summable (simpleSymmetricStepDistribution d)
    (by rwa [simpleSymmetric_support_affine_dimension])


end
end DirectedPolymer.Internal.ReferenceWalkEstimates
