module
public import DirectedPolymer.RecurrentCollisions.ReferenceWalkCollisionLocalTimeLaplaceTransform
public import DirectedPolymer.RecurrentCollisions.Providers.Support.Pair
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.RecurrentCollisions.Proofs
public section

open CollisionSecondMoments
variable {d : ℕ+} {n : ℕ}

@[expose] noncomputable def visit (a c : PathIncrements d n) (i : ℕ) : ℝ :=
  if incrementPrefixSum a i = incrementPrefixSum c i then 1 else 0

@[expose] noncomputable def remainderWeight (b : ℝ) (a c : PathIncrements d n) (i : ℕ) : ℝ :=
  ∏ j : Fin n, if i ≤ j.val then (1 + (Real.exp (-b) - 1) * visit a c (j.val+1)) else 1

lemma product_expo (b : ℝ) (a c : PathIncrements d n) :
    (∏ j : Fin n, (1 + (Real.exp (-b) - 1) * visit a c (j.val+1))) = expo b a c := by
  unfold expo pathCollisionLocalTime
  rw [mul_comm, Real.exp_nat_mul, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro j _
  simp only [visit,pathPosition_eq_incrementPrefixSum, Nat.sub_zero, zero_add]
  split <;> simp

lemma visit_expand (b : ℝ) (a c : PathIncrements d n) :
    1 - expo b a c = (1 - Real.exp (-b)) *
      ∑ j : Fin n, visit a c (j.val+1) * remainderWeight b a c (j.val+1) := by
  rw [← product_expo, Finset.prod_one_add_ordered', ← neg_sub (Real.exp (-b)) 1,neg_mul,
    show ∀ x : ℝ, 1 - (1+x) = -x from fun x => by ring, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc,remainderWeight,Finset.prod_filter]
  rfl

lemma visit_tail_nn (b : ℝ) (a c : PathIncrements d n) (i : ℕ) :
    0 ≤ visit a c i * remainderWeight b a c i := by
  refine mul_nonneg (by unfold visit; split <;> norm_num) (Finset.prod_nonneg ?_)
  intro j _
  unfold visit
  split_ifs <;> simp [le_of_lt (Real.exp_pos _)]

lemma tail_cut (m l : ℕ) (b : ℝ) (a c : PathIncrements d m) (x y : PathIncrements d l) :
    visit (Fin.append a x) (Fin.append c y) m *
      remainderWeight b (Fin.append a x) (Fin.append c y) m = visit a c m * expo b x y := by
  have hv : visit (Fin.append a x) (Fin.append c y) m = visit a c m := by
    simp only [visit, collision_at_append_cut]
  rw [hv]
  by_cases h : incrementPrefixSum a m = incrementPrefixSum c m
  · congr 1
    rw [remainderWeight, Fin.prod_univ_add, ← product_expo]
    rw [Finset.prod_eq_one (f := fun j : Fin m =>
      if m ≤ (Fin.castAdd l j).val then
        1 + (Real.exp (-b) - 1) * visit (Fin.append a x) (Fin.append c y)
          ((Fin.castAdd l j).val + 1) else 1) (fun j _ => ite_eq_right (Nat.not_le.mpr j.isLt)),
      one_mul]
    apply Finset.prod_congr rfl
    intro j _
    rw [ite_eq_left (show m ≤ (Fin.natAdd m j).val from Nat.le_add_right _ _)]
    simp only [visit, Fin.val_natAdd, Nat.add_assoc, incrementPrefixSum_append_right]
    rw [← incrementPrefixSum_length a, ← incrementPrefixSum_length c, h]
    simp only [add_right_inj]
  · simp [visit,h]

end
end DirectedPolymer.Internal.RecurrentCollisions.Proofs
