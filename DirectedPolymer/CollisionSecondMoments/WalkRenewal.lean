module

public import DirectedPolymer.CollisionSecondMoments.WalkProducts

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.CollisionSecondMoments
@[expose] public section

noncomputable def collisionMoment {d : ℕ+} (p : PMF (LatticeSite d))
    (χ : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ∑' a : PathIncrements d n, ∑' b : PathIncrements d n,
    referencePathProbability p a * referencePathProbability p b * collisionProduct χ a b

theorem tsum_finite_sum {α ι : Type*} [Fintype ι] (f : α → ι → ℝ≥0∞) :
    (∑' a, ∑ i, f a i) = ∑ i, ∑' a, f a i := by
  calc
    _ = ∑' a, ∑' i, f a i := tsum_congr (fun a => (tsum_fintype (f a)).symm)
    _ = ∑' i, ∑' a, f a i := ENNReal.tsum_comm
    _ = _ := tsum_fintype _

theorem pair_referenceProbability_total {d : ℕ+}
    (p : PMF (LatticeSite d)) (n : ℕ) :
    (∑' a : PathIncrements d n, ∑' b : PathIncrements d n,
      referencePathProbability p a * referencePathProbability p b) = 1 := by
  simp_rw [ENNReal.tsum_mul_left, referencePathProbability_total, mul_one]
  exact referencePathProbability_total p n

theorem collisionMoment_expansion {d : ℕ+} (p : PMF (LatticeSite d))
    (χ : ℝ≥0∞) (n : ℕ) :
    collisionMoment p χ n = 1 + ∑ j : Fin n,
      ∑' a : PathIncrements d n, ∑' b : PathIncrements d n,
        referencePathProbability p a * referencePathProbability p b *
          (collisionReward χ a b j * collisionTailProduct χ a b (j.val + 1)) := by
  unfold collisionMoment
  simp_rw [collisionProduct_expansion, mul_add, mul_one, Finset.mul_sum,
    ENNReal.tsum_add, tsum_finite_sum]
  rw [pair_referenceProbability_total]

theorem tsum_pair_append {d : ℕ+} (A B : ℕ)
    (f : PathIncrements d (A+B) → PathIncrements d (A+B) → ℝ≥0∞) :
    (∑' a, ∑' b, f a b) =
      ∑' a : PathIncrements d A, ∑' b : PathIncrements d A,
        ∑' c : PathIncrements d B, ∑' e : PathIncrements d B,
          f (Fin.append a c) (Fin.append b e) := by
  rw [tsum_increment_append A B]
  apply tsum_congr
  intro a
  simp_rw [tsum_increment_append A B]
  rw [ENNReal.tsum_comm]

/-- A selected meeting resets the difference walk; earlier actual meetings are unrestricted. -/
theorem collisionReward_tail_append {d : ℕ+} {A B : ℕ} (hA : 0 < A) (χ : ℝ≥0∞)
    (a b : PathIncrements d A) (c e : PathIncrements d B) :
    collisionReward χ (Fin.append a c) (Fin.append b e)
        ⟨A-1, by omega⟩ *
      collisionTailProduct χ (Fin.append a c) (Fin.append b e) A =
    (if incrementPrefixSum a A = incrementPrefixSum b A then χ else 0) *
      collisionProduct χ c e := by
  unfold collisionReward
  have hidx : A-1+1=A := by omega
  simp only [hidx, collision_at_append_cut]
  by_cases h : incrementPrefixSum a A = incrementPrefixSum b A
  · rw [ite_eq_left h, collisionTailProduct_append χ a b c e h]
  · rw [ite_eq_right h, zero_mul, zero_mul]

theorem collision_probability_prefix {d : ℕ+} (p : PMF (LatticeSite d)) (n : ℕ) :
    referenceWalkCollisionProbability p n =
      ∑' a : PathIncrements d n, ∑' b : PathIncrements d n,
        referencePathProbability p a * referencePathProbability p b *
          (if incrementPrefixSum a n = incrementPrefixSum b n then 1 else 0) := by
  unfold referenceWalkCollisionProbability
  simp only [pathPosition_eq_incrementPrefixSum, Nat.sub_zero, zero_add]

theorem tsum_pair_multiply {α β γ δ : Type*}
    (u : α → β → ℝ≥0∞) (v : γ → δ → ℝ≥0∞) :
    (∑' a, ∑' b, ∑' c, ∑' e, u a b * v c e) =
      (∑' a, ∑' b, u a b) * (∑' c, ∑' e, v c e) := by
  simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

/-- Select one collision; earlier collisions may occur without being selected. -/
theorem selected_collision_sum {d : ℕ+} (p : PMF (LatticeSite d))
    (χ : ℝ≥0∞) (A B : ℕ) (hA : 0 < A) :
    (∑' a : PathIncrements d (A+B), ∑' b : PathIncrements d (A+B),
      referencePathProbability p a * referencePathProbability p b *
        (collisionReward χ a b ⟨A-1, by omega⟩ * collisionTailProduct χ a b A)) =
      χ * referenceWalkCollisionProbability p A * collisionMoment p χ B := by
  rw [tsum_pair_append A B]
  simp_rw [referencePathProbability_append, collisionReward_tail_append hA]
  calc
    _ = ∑' a : PathIncrements d A, ∑' b : PathIncrements d A,
        ∑' c : PathIncrements d B, ∑' e : PathIncrements d B,
          (referencePathProbability p a * referencePathProbability p b *
            (if incrementPrefixSum a A = incrementPrefixSum b A then 1 else 0)) *
          (χ * (referencePathProbability p c * referencePathProbability p e *
            collisionProduct χ c e)) := by
      apply tsum_congr
      intro a
      apply tsum_congr
      intro b
      apply tsum_congr
      intro c
      apply tsum_congr
      intro e
      by_cases h : incrementPrefixSum a A = incrementPrefixSum b A
      · rw [ite_eq_left h, ite_eq_left h, mul_one]
        ac_rfl
      · rw [ite_eq_right h, ite_eq_right h]
        simp only [zero_mul, mul_zero]
    _ = _ := by
      rw [tsum_pair_multiply, ← collision_probability_prefix]
      simp_rw [ENNReal.tsum_mul_left]
      change referenceWalkCollisionProbability p A * (χ * collisionMoment p χ B) = _
      ac_rfl

/-- First selected positive collision, followed by the same finite collision product. -/
theorem collisionMoment_renewal {d : ℕ+} (p : PMF (LatticeSite d))
    (χ : ℝ≥0∞) (n : ℕ) :
    collisionMoment p χ n = 1 + ∑ j : Fin n,
      χ * referenceWalkCollisionProbability p (j.val + 1) *
        collisionMoment p χ (n - (j.val + 1)) := by
  rw [collisionMoment_expansion]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hj : j.val+1 ≤ n := Nat.succ_le_of_lt j.isLt
  have h := selected_collision_sum p χ (j.val+1) (n-(j.val+1)) (Nat.succ_pos _)
  unfold collisionReward at h ⊢
  simp only [Nat.add_sub_cancel] at h
  rw [Nat.add_sub_of_le hj] at h
  exact h

end
end DirectedPolymer.Internal.CollisionSecondMoments
