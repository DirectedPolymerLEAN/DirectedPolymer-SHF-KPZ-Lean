module
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import DirectedPolymer.CollisionSecondMoments.WalkRenewal
public import DirectedPolymer.ReferenceWalkEstimates.Proofs.WalkIdentities
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology RealInnerProductSpace BoundedContinuousFunction
universe uι u uα uγ
namespace DirectedPolymer.Internal.LocalRenewal.Proofs
public section


namespace Poly
open DirectedPolymer.Internal.CollisionSecondMoments

/- Adapted from CollisionSecondMoments.WalkRenewal. Keep the common endpoint
condition on the tail after the first selected collision. -/
variable {d : ℕ+}

noncomputable abbrev meet {n : ℕ} (a b : PathIncrements d n) : ℝ≥0∞ :=
  if incrementPrefixSum a n = incrementPrefixSum b n then 1 else 0

noncomputable abbrev pair (p : PMF (LatticeSite d)) (χ : ℝ≥0∞) (n : ℕ) :=
  ∑' a : PathIncrements d n, ∑' b : PathIncrements d n,
    referencePathProbability p a * referencePathProbability p b * meet a b *
      collisionProduct χ a b

lemma meet_append {A B : ℕ} (a b : PathIncrements d A) (c e : PathIncrements d B)
    (h : incrementPrefixSum a A = incrementPrefixSum b A) :
    meet (Fin.append a c) (Fin.append b e) = meet c e := by
  simp only [meet, incrementPrefixSum_append_right, ← incrementPrefixSum_length a,
    ← incrementPrefixSum_length b, h, add_right_inj]

lemma selected (p : PMF (LatticeSite d)) (χ : ℝ≥0∞) (A B : ℕ) (hA : 0 < A) :
    (∑' a : PathIncrements d (A+B), ∑' b : PathIncrements d (A+B),
      referencePathProbability p a * referencePathProbability p b * meet a b *
        (collisionReward χ a b ⟨A-1, by omega⟩ * collisionTailProduct χ a b A)) =
      χ * referenceWalkCollisionProbability p A * pair p χ B := by
  rw [tsum_pair_append A B]
  simp_rw [referencePathProbability_append, collisionReward_tail_append hA]
  calc
    _ = ∑' a : PathIncrements d A, ∑' b : PathIncrements d A,
        ∑' c : PathIncrements d B, ∑' e : PathIncrements d B,
          (referencePathProbability p a * referencePathProbability p b *
            (if incrementPrefixSum a A = incrementPrefixSum b A then 1 else 0)) *
          (χ * (referencePathProbability p c * referencePathProbability p e *
            meet c e * collisionProduct χ c e)) := by
      refine tsum_congr fun a => tsum_congr fun b => tsum_congr fun c => tsum_congr fun e => ?_
      by_cases h : incrementPrefixSum a A = incrementPrefixSum b A
      · rw [ite_eq_left h, ite_eq_left h, mul_one, meet_append a b c e h]
        ac_rfl
      · rw [ite_eq_right h, ite_eq_right h]
        simp only [zero_mul, mul_zero]
    _ = _ := by
      rw [tsum_pair_multiply, ← collision_probability_prefix]
      simp_rw [ENNReal.tsum_mul_left]
      change referenceWalkCollisionProbability p A * (χ * pair p χ B) = _
      ac_rfl

lemma first_selected (p : PMF (LatticeSite d)) (χ : ℝ≥0∞) (n : ℕ) :
    pair p χ n = referenceWalkCollisionProbability p n + ∑ j ∈ Finset.range n,
      χ * referenceWalkCollisionProbability p (j + 1) * pair p χ (n - (j+1)) := by
  unfold pair
  simp_rw [collisionProduct_expansion (n := n), mul_add, mul_one, Finset.mul_sum,
    ENNReal.tsum_add, tsum_finite_sum]
  rw [← Fin.sum_univ_eq_sum_range, collision_probability_prefix p n]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : j.val+1 ≤ n := Nat.succ_le_of_lt j.isLt
  have h := selected p χ (j.val+1) (n-(j.val+1)) (Nat.succ_pos _)
  unfold collisionReward at h ⊢
  simp only [Nat.add_sub_cancel] at h
  rw [Nat.add_sub_of_le hj] at h
  exact h

lemma pair_zero (p : PMF (LatticeSite d)) (χ : ℝ≥0∞) : pair p χ 0 = 1 := by
  simpa [pair,meet,collisionProduct,incrementPrefixSum] using pair_referenceProbability_total p 0

end Poly

end
end DirectedPolymer.Internal.LocalRenewal.Proofs
