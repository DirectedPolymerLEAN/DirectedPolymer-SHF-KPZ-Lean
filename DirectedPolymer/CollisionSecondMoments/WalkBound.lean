module

public import DirectedPolymer.CollisionSecondMoments.WalkRenewal

set_option autoImplicit false
set_option linter.unusedVariables false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.CollisionSecondMoments
public section

theorem collision_probability_sum_le_green {d : ℕ+}
    (p : PMF (LatticeSite d)) (n : ℕ) :
    (∑ j : Fin n, referenceWalkCollisionProbability p (j.val+1)) ≤
      referenceWalkCollisionGreenFunction p := by
  let i : Fin n → ℕ+ := fun j => ⟨j.val+1, Nat.succ_pos _⟩
  have hi : Function.Injective i := by
    intro j k h
    apply Fin.ext
    have hval := congrArg (fun t : ℕ+ => t.val) h
    exact Nat.add_right_cancel hval
  have h := ENNReal.tsum_comp_le_tsum_of_injective hi
    (fun j : ℕ+ => referenceWalkCollisionProbability p j.val)
  change (∑' j : Fin n, referenceWalkCollisionProbability p (j.val+1)) ≤
    referenceWalkCollisionGreenFunction p at h
  simpa only [tsum_fintype] using h

theorem geometric_reciprocal_recurrence (r : ℝ≥0∞) :
    1 + r * (1-r)⁻¹ = (1-r)⁻¹ := by
  calc
    _ = r^0 + ∑' k : ℕ, r^(k+1) := by
      rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
      simp only [pow_zero, pow_succ']
    _ = ∑' k : ℕ, r^k := (tsum_eq_zero_add' ENNReal.summable).symm
    _ = _ := ENNReal.tsum_geometric r

/-- The finite collision moment is bounded by the nonnegative geometric series. -/
theorem collisionMoment_le_geometric {d : ℕ+} (p : PMF (LatticeSite d))
    (χ : ℝ≥0∞) (n : ℕ) :
    collisionMoment p χ n ≤ (1-χ*referenceWalkCollisionGreenFunction p)⁻¹ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [collisionMoment_renewal]
    let C : ℝ≥0∞ := (1-χ*referenceWalkCollisionGreenFunction p)⁻¹
    calc
      _ ≤ 1 + ∑ j : Fin n, χ * referenceWalkCollisionProbability p (j.val+1) * C := by
        apply add_le_add le_rfl
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul' le_rfl (ih (n-(j.val+1)) (by have := j.isLt; omega))
      _ = 1 + (χ * (∑ j : Fin n, referenceWalkCollisionProbability p (j.val+1))) * C := by
        rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ 1 + (χ * referenceWalkCollisionGreenFunction p) * C := by
        exact add_le_add le_rfl
          (mul_le_mul' (mul_le_mul' le_rfl (collision_probability_sum_le_green p n)) le_rfl)
      _ = _ := geometric_reciprocal_recurrence (χ * referenceWalkCollisionGreenFunction p)

/-- Exact approved target, including zero variance and an infinite Green function. -/
theorem uniform_collision_moment_bound :
    ∀ {d : ℕ+} (p : PMF (LatticeSite d)) (χ : ℝ≥0∞)
      (hSmall : χ * referenceWalkCollisionGreenFunction p < 1) (n : ℕ),
      (∑' a : PathIncrements d n, ∑' b : PathIncrements d n,
        referencePathProbability p a * referencePathProbability p b *
          (1 + χ) ^ pathCollisionLocalTime n a b) ≤
        (1 - χ * referenceWalkCollisionGreenFunction p)⁻¹ := by
  intro d p χ hSmall n
  simpa only [collisionMoment, collisionProduct_eq_power] using
    collisionMoment_le_geometric p χ n

end
end DirectedPolymer.Internal.CollisionSecondMoments
