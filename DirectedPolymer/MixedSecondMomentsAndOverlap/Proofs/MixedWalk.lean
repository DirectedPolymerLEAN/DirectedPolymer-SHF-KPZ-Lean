module
public import DirectedPolymer.CollisionSecondMoments.WalkRenewal
import Mathlib.Tactic

public import DirectedPolymer.ReferenceWalk.DifferenceStepDistribution
public import DirectedPolymer.FiniteVolume.Overlaps
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Finset.Range

public import DirectedPolymer.MixedSecondMomentsAndOverlap.D1
public import DirectedPolymer.MixedSecondMomentsAndOverlap.D2
public import DirectedPolymer.MixedSecondMomentsAndOverlap.D3
public import DirectedPolymer.MixedSecondMomentsAndOverlap.D4

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
@[expose] public section

open CollisionSecondMoments

section
variable {d : ℕ+} (x y : LatticeSite d)


noncomputable def mixedReward {n : ℕ} (χ : ℝ≥0∞)
    (a b : PathIncrements d n) (j : Fin n) : ℝ≥0∞ :=
  if x + incrementPrefixSum a (j.val + 1) = y + incrementPrefixSum b (j.val + 1)
  then χ else 0

noncomputable def mixedProduct {n : ℕ} (χ : ℝ≥0∞)
    (a b : PathIncrements d n) : ℝ≥0∞ :=
  ∏ j : Fin n, (1 + mixedReward x y χ a b j)

noncomputable def mixedTail {n : ℕ} (χ : ℝ≥0∞)
    (a b : PathIncrements d n) (i : ℕ) : ℝ≥0∞ :=
  ∏ j : Fin n, if i ≤ j.val then (1 + mixedReward x y χ a b j) else 1

theorem mixedProduct_eq_power (n : ℕ) (χ : ℝ≥0∞)
    (a b : PathIncrements d n) :
    mixedProduct x y χ a b = (1 + χ) ^ pathCollisionLocalTimeFromSites x y a b := by
  unfold mixedProduct pathCollisionLocalTimeFromSites

  simp only [pathPosition_eq_incrementPrefixSum, Nat.sub_zero]
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Fintype.prod_equiv (finCongr (min_self n).symm)
  intro j
  simp only [finCongr_apply, Fin.val_cast]
  unfold mixedReward
  split_ifs <;> simp only [pow_one, pow_zero, add_zero]

theorem mixedProduct_expansion {n : ℕ} (χ : ℝ≥0∞)
    (a b : PathIncrements d n) :
    mixedProduct x y χ a b = 1 + ∑ j : Fin n,
      mixedReward x y χ a b j * mixedTail x y χ a b (j.val + 1) := by
  unfold mixedProduct
  rw [Finset.prod_one_add_ordered']
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  unfold mixedTail
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro k _
  congr 1

theorem mixedTail_append {A B : ℕ} (χ : ℝ≥0∞)
    (a b : PathIncrements d A) (c e : PathIncrements d B)
    (h : x + incrementPrefixSum a A = y + incrementPrefixSum b A) :
    mixedTail x y χ (Fin.append a c) (Fin.append b e) A =
      collisionProduct χ c e := by
  unfold mixedTail
  rw [Fin.prod_univ_add]
  have hleft : (∏ j : Fin A,
      if A ≤ (Fin.castAdd B j).val then
        (1 + mixedReward x y χ (Fin.append a c) (Fin.append b e) (Fin.castAdd B j))
      else 1) = 1 := by
    apply Finset.prod_eq_one
    intro j _
    exact ite_eq_right (Nat.not_le.mpr j.isLt)
  rw [hleft, one_mul]
  unfold collisionProduct
  apply Finset.prod_congr rfl
  intro j _
  rw [ite_eq_left (show A ≤ (Fin.natAdd A j).val from Nat.le_add_right _ _)]
  unfold mixedReward collisionReward
  simp only [Fin.val_natAdd, Nat.add_assoc,
    incrementPrefixSum_append_right]
  rw [← incrementPrefixSum_length a, ← incrementPrefixSum_length b, ← add_assoc, ← add_assoc, h]
  simp only [add_right_inj]

noncomputable def mixedMoment (p : PMF (LatticeSite d))
    (χ : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ∑' a : PathIncrements d n, ∑' b : PathIncrements d n,
    referencePathProbability p a * referencePathProbability p b * mixedProduct x y χ a b

theorem mixedMoment_expansion (p : PMF (LatticeSite d))
    (χ : ℝ≥0∞) (n : ℕ) :
    mixedMoment x y p χ n = 1 + ∑ j : Fin n,
      ∑' a : PathIncrements d n, ∑' b : PathIncrements d n,
        referencePathProbability p a * referencePathProbability p b *
          (mixedReward x y χ a b j * mixedTail x y χ a b (j.val + 1)) := by
  unfold mixedMoment
  simp_rw [mixedProduct_expansion, mul_add, mul_one, Finset.mul_sum,
    ENNReal.tsum_add, tsum_finite_sum]
  rw [pair_referenceProbability_total]

theorem mixedReward_tail_append {A B : ℕ} (hA : 0 < A) (χ : ℝ≥0∞)
    (a b : PathIncrements d A) (c e : PathIncrements d B) :
    mixedReward x y χ (Fin.append a c) (Fin.append b e)
        ⟨A-1, by omega⟩ *
      mixedTail x y χ (Fin.append a c) (Fin.append b e) A =
    (if x + incrementPrefixSum a A = y + incrementPrefixSum b A then χ else 0) *
      collisionProduct χ c e := by
  unfold mixedReward
  have hidx : A-1+1=A := by omega
  simp only [hidx, incrementPrefixSum_append_left a c le_rfl,
    incrementPrefixSum_append_left b e le_rfl]
  by_cases h : x + incrementPrefixSum a A = y + incrementPrefixSum b A
  · rw [ite_eq_left h, mixedTail_append x y χ a b c e h]
  · rw [ite_eq_right h, zero_mul, zero_mul]

theorem meetingPrefix (p : PMF (LatticeSite d)) (n : ℕ) :
    referenceWalkCollisionProbabilityFromSites p x y n =
      ∑' a : PathIncrements d n, ∑' b : PathIncrements d n,
        referencePathProbability p a * referencePathProbability p b *
          (if x + incrementPrefixSum a n = y + incrementPrefixSum b n then 1 else 0) := by
  simp only [referenceWalkCollisionProbabilityFromSites, referenceWalkTransitionProbability,
    pathPosition_eq_incrementPrefixSum, Nat.sub_zero]
  symm
  refine Eq.trans ?_ (tsum_group_endpoint (referencePathProbability p)
    (fun a : PathIncrements d n => x + incrementPrefixSum a n)
    (fun z => ∑' b : PathIncrements d n, if y + incrementPrefixSum b n = z then
      referencePathProbability p b else 0))
  apply tsum_congr
  intro a
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro b
  by_cases h : x + incrementPrefixSum a n = y + incrementPrefixSum b n
  · rw [ite_eq_left h, ite_eq_left h.symm, mul_one]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero, mul_zero]

theorem selectedMeeting (p : PMF (LatticeSite d))
    (χ : ℝ≥0∞) (A B : ℕ) (hA : 0 < A) :
    (∑' a : PathIncrements d (A+B), ∑' b : PathIncrements d (A+B),
      referencePathProbability p a * referencePathProbability p b *
        (mixedReward x y χ a b ⟨A-1, by omega⟩ * mixedTail x y χ a b A)) =
      χ * referenceWalkCollisionProbabilityFromSites p x y A * collisionMoment p χ B := by
  rw [tsum_pair_append A B]
  simp_rw [referencePathProbability_append, mixedReward_tail_append x y hA]
  calc
    _ = ∑' a : PathIncrements d A, ∑' b : PathIncrements d A,
        ∑' c : PathIncrements d B, ∑' e : PathIncrements d B,
          (referencePathProbability p a * referencePathProbability p b *
            (if x + incrementPrefixSum a A = y + incrementPrefixSum b A then 1 else 0)) *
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
      by_cases h : x + incrementPrefixSum a A = y + incrementPrefixSum b A
      · rw [ite_eq_left h, ite_eq_left h, mul_one]
        ac_rfl
      · rw [ite_eq_right h, ite_eq_right h]
        simp only [zero_mul, mul_zero]
    _ = _ := by
      rw [tsum_pair_multiply, ← meetingPrefix x y]
      simp_rw [ENNReal.tsum_mul_left]
      change referenceWalkCollisionProbabilityFromSites p x y A * (χ * collisionMoment p χ B) = _
      ac_rfl

/-- First selected positive collision, followed by the same finite collision product. -/
theorem mixedMoment_renewal (p : PMF (LatticeSite d))
    (χ : ℝ≥0∞) (n : ℕ) :
    mixedMoment x y p χ n = 1 + ∑ j : Fin n,
      χ * referenceWalkCollisionProbabilityFromSites p x y (j.val + 1) *
        collisionMoment p χ (n - (j.val + 1)) := by
  rw [mixedMoment_expansion]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hj : j.val+1 ≤ n := Nat.succ_le_of_lt j.isLt
  have h := selectedMeeting x y p χ (j.val+1) (n-(j.val+1)) (Nat.succ_pos _)
  unfold mixedReward at h ⊢
  simp only [Nat.add_sub_cancel] at h
  rw [Nat.add_sub_of_le hj] at h
  exact h

end

end
end DirectedPolymer.Internal.MixedSecondMomentsAndOverlap.Proofs
