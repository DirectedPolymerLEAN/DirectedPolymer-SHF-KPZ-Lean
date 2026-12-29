module

public import DirectedPolymer.CollisionSecondMoments.WalkIdentity
public import DirectedPolymer.RandomEnvironment.Proofs.FirstMoments
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.CollisionSecondMoments
@[expose] public section

noncomputable def collisionReward {d : ℕ+} {n : ℕ} (χ : ℝ≥0∞)
    (a b : PathIncrements d n) (j : Fin n) : ℝ≥0∞ :=
  if incrementPrefixSum a (j.val + 1) = incrementPrefixSum b (j.val + 1)
  then χ else 0

noncomputable def collisionProduct {d : ℕ+} {n : ℕ} (χ : ℝ≥0∞)
    (a b : PathIncrements d n) : ℝ≥0∞ :=
  ∏ j : Fin n, (1 + collisionReward χ a b j)

noncomputable def collisionTailProduct {d : ℕ+} {n : ℕ} (χ : ℝ≥0∞)
    (a b : PathIncrements d n) (i : ℕ) : ℝ≥0∞ :=
  ∏ j : Fin n, if i ≤ j.val then (1 + collisionReward χ a b j) else 1

theorem collisionProduct_eq_power {d : ℕ+} (n : ℕ) (χ : ℝ≥0∞)
    (a b : PathIncrements d n) :
    collisionProduct χ a b = (1 + χ) ^ pathCollisionLocalTime n a b := by
  unfold collisionProduct pathCollisionLocalTime
  simp only [pathPosition_eq_incrementPrefixSum, Nat.sub_zero, zero_add]
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro j _
  unfold collisionReward
  split_ifs <;> simp only [pow_one, pow_zero, add_zero]

theorem collisionProduct_expansion {d : ℕ+} {n : ℕ} (χ : ℝ≥0∞)
    (a b : PathIncrements d n) :
    collisionProduct χ a b = 1 + ∑ j : Fin n,
      collisionReward χ a b j * collisionTailProduct χ a b (j.val + 1) := by
  unfold collisionProduct
  rw [Finset.prod_one_add_ordered']
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  unfold collisionTailProduct
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro k _
  congr 1

theorem collisionTailProduct_append {d : ℕ+} {A B : ℕ} (χ : ℝ≥0∞)
    (a b : PathIncrements d A) (c e : PathIncrements d B)
    (h : incrementPrefixSum a A = incrementPrefixSum b A) :
    collisionTailProduct χ (Fin.append a c) (Fin.append b e) A =
      collisionProduct χ c e := by
  unfold collisionTailProduct
  rw [Fin.prod_univ_add]
  have hleft : (∏ j : Fin A,
      if A ≤ (Fin.castAdd B j).val then
        (1 + collisionReward χ (Fin.append a c) (Fin.append b e) (Fin.castAdd B j))
      else 1) = 1 := by
    apply Finset.prod_eq_one
    intro j _
    exact ite_eq_right (Nat.not_le.mpr j.isLt)
  rw [hleft, one_mul]
  unfold collisionProduct
  apply Finset.prod_congr rfl
  intro j _
  rw [ite_eq_left (show A ≤ (Fin.natAdd A j).val from Nat.le_add_right _ _)]
  unfold collisionReward
  simp only [Fin.val_natAdd, Nat.add_assoc,
    incrementPrefixSum_append_right]
  rw [← incrementPrefixSum_length a, ← incrementPrefixSum_length b, h]
  simp only [add_right_inj]

theorem collision_at_append_cut {d : ℕ+} {A B : ℕ}
    (a b : PathIncrements d A) (c e : PathIncrements d B) :
    (incrementPrefixSum (Fin.append a c) A = incrementPrefixSum (Fin.append b e) A) ↔
      incrementPrefixSum a A = incrementPrefixSum b A := by
  rw [incrementPrefixSum_append_left a c le_rfl,
    incrementPrefixSum_append_left b e le_rfl]

end
end DirectedPolymer.Internal.CollisionSecondMoments
