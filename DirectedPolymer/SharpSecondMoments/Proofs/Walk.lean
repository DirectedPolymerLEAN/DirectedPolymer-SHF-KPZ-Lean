module

public import DirectedPolymer.CollisionSecondMoments
import DirectedPolymer.CollisionSecondMoments.WalkBound

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.SharpSecondMoments.Proofs
public section

open DirectedPolymer.Internal.CollisionSecondMoments

theorem referenceWalk_collision_moment_monotone_and_iSup : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (χ : ℝ≥0∞),
  let M : ℕ → ℝ≥0∞ := fun n =>
    ∑' a : PathIncrements d n, ∑' b : PathIncrements d n,
      referencePathProbability p a * referencePathProbability p b *
        (1 + χ) ^ pathCollisionLocalTime n a b
  Monotone M ∧ (⨆ n : ℕ, M n) = (1 - χ * referenceWalkCollisionGreenFunction p)⁻¹
) := by
  intro d p χ M
  have hM : M = collisionMoment p χ := by
    funext n
    simp only [M, collisionMoment, collisionProduct_eq_power]
  rw [hM]
  let F (n j : ℕ) := χ * referenceWalkCollisionProbability p (j + 1) *
    collisionMoment p χ (n - (j + 1))
  have hrenew (n : ℕ) :
      collisionMoment p χ n = 1 + ∑ j ∈ Finset.range n, F n j := by
    rw [collisionMoment_renewal, ← Fin.sum_univ_eq_sum_range]
  -- Increase the remaining time in every old summand, then include the new one.
  have hmono : Monotone (collisionMoment p χ) := by
    apply monotone_nat_of_le_succ
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rw [hrenew n, hrenew (n + 1), Finset.sum_range_succ]
      apply add_le_add le_rfl
      refine le_trans ?_ (le_add_right le_rfl)
      apply Finset.sum_le_sum
      intro j hj
      have hjn := Finset.mem_range.mp hj
      unfold F
      rw [show n + 1 - (j + 1) = (n - (j + 1)) + 1 by omega]
      exact mul_le_mul' le_rfl (ih (n - (j + 1)) (by omega))
  refine ⟨hmono, le_antisymm (iSup_le (collisionMoment_le_geometric p χ)) ?_⟩
  let S := ⨆ n : ℕ, collisionMoment p χ n
  let G (b : ℕ) := ∑ j ∈ Finset.range b, referenceWalkCollisionProbability p (j + 1)
  have hG : referenceWalkCollisionGreenFunction p = ⨆ b, G b := by
    unfold referenceWalkCollisionGreenFunction
    rw [← Equiv.pnatEquivNat.symm.tsum_eq, ENNReal.tsum_eq_iSup_nat]
    rfl
  -- Keep the first b terms at duration n + b. Each has at least n steps left.
  have hcut (b n : ℕ) : 1 + χ * G b * collisionMoment p χ n ≤ S := by
    refine le_trans ?_ (le_iSup (collisionMoment p χ) (n + b))
    rw [hrenew (n + b)]
    apply add_le_add le_rfl
    unfold G
    rw [Finset.mul_sum, Finset.sum_mul]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset
      (Finset.range_mono (Nat.le_add_left b n)) (f := F (n + b)))
    apply Finset.sum_le_sum
    intro j hj
    have hjb := Finset.mem_range.mp hj
    exact mul_le_mul' le_rfl (hmono (show n ≤ n + b - (j + 1) by omega))
  -- Take suprema without subtracting or dividing potentially infinite quantities.
  let ρ := χ * referenceWalkCollisionGreenFunction p
  have hS : 1 + ρ * S ≤ S := by
    unfold ρ
    rw [hG, ENNReal.mul_iSup χ G, ENNReal.iSup_mul, ENNReal.add_iSup]
    refine iSup_le fun b => ?_
    rw [ENNReal.mul_iSup (χ * G b) (collisionMoment p χ), ENNReal.add_iSup]
    exact iSup_le (hcut b)
  rw [← ENNReal.tsum_geometric, ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro k
  change (∑ j ∈ Finset.range k, ρ ^ j) ≤ S
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_succ', pow_zero, ← Finset.mul_sum]
    rw [add_comm]
    exact le_trans (add_le_add le_rfl (mul_le_mul' le_rfl ih)) hS

end
end DirectedPolymer.Internal.SharpSecondMoments.Proofs
