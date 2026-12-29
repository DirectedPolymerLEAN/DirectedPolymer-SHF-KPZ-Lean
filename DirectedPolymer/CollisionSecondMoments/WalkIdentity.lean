module

public import DirectedPolymer.ReferenceWalk.CollisionGreenFunction
public import DirectedPolymer.ReferenceWalk.PathCollisionLocalTime
public import DirectedPolymer.ReferenceWalk.TransitionProbability
public import DirectedPolymer.FiniteVolume.Identities.Concatenation

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.CollisionSecondMoments
public section

/-- Group the weights of two independent objects by their common image. -/
theorem common_image_probability {α β : Type*} [DecidableEq β]
    (u : α → ℝ≥0∞) (f : α → β) :
    (∑' a, ∑' b, u a * u b * (if f a = f b then 1 else 0)) =
      ∑' z, (∑' a, if f a = z then u a else 0) ^ 2 := by
  classical
  calc
    _ = ∑' a, u a * (∑' b, if f b = f a then u b else 0) := by
      apply tsum_congr
      intro a
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro b
      by_cases h : f a = f b
      · rw [ite_eq_left h, ite_eq_left h.symm, mul_one]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero, mul_zero]
    _ = ∑' z, (∑' a, if f a = z then u a else 0) *
        (∑' b, if f b = z then u b else 0) :=
      DirectedPolymer.Internal.tsum_group_endpoint u f
        (fun z => ∑' b, if f b = z then u b else 0)
    _ = _ := by simp only [pow_two]

/-- Collision at one fixed time is the square sum of the endpoint law. -/
theorem collision_probability_identity :
    ∀ {d : ℕ+} (p : PMF (LatticeSite d)) (n : ℕ),
      referenceWalkCollisionProbability p n =
        ∑' z : LatticeSite d,
          (referenceWalkTransitionProbability p 0 n (Nat.zero_le n) 0 z) ^ 2 := by
  intro d p n
  simpa only [referenceWalkCollisionProbability, referenceWalkTransitionProbability,
    Nat.sub_zero] using
    common_image_probability (referencePathProbability p)
      (fun a : PathIncrements d n =>
        pathPosition 0 n 0 a ⟨n, Nat.zero_le n, le_rfl⟩)

end
end DirectedPolymer.Internal.CollisionSecondMoments
