module
public import DirectedPolymer.PolymerAndWalkIdentities.D1
public import DirectedPolymer.PolymerAndWalkIdentities.D2
public import DirectedPolymer.PolymerAndWalkIdentities.D3
public import DirectedPolymer.PolymerAndWalkIdentities.D4
public import DirectedPolymer.PolymerAndWalkIdentities.D5
public import DirectedPolymer.PolymerAndWalkIdentities.D6
public import DirectedPolymer.PolymerAndWalkIdentities.D7
public import DirectedPolymer.PolymerAndWalkIdentities.Proofs.Return
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs
@[expose] public section

open ReferenceWalkEstimates
variable {d : ℕ+} {n : ℕ}

lemma difference_mass (p : PMF (LatticeSite d)) (c : PathIncrements d n) :
    (∑' a : PathIncrements d n, referencePathProbability p a *
        referencePathProbability p (a - c)) = referencePathProbability (differenceStepDistribution p) c := by
  induction n with
  | zero => simp [referencePathProbability]
  | succ n ih =>
    obtain ⟨⟨b,e⟩, rfl⟩ := (Fin.appendEquiv n 1).surjective c
    change (∑' a : PathIncrements d (n+1), referencePathProbability p a *
        referencePathProbability p (a - Fin.append b e)) =
      referencePathProbability (differenceStepDistribution p) (Fin.append b e)
    have hs (a : PathIncrements d n) (z : PathIncrements d 1) :
        Fin.append a z - Fin.append b e = Fin.append (a-b) (z-e) := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
    have h1 : (∑' z : PathIncrements d 1, referencePathProbability p z *
        referencePathProbability p (z-e)) = referencePathProbability (differenceStepDistribution p) e := by
      rw [← (Equiv.funUnique (Fin 1) (LatticeSite d)).symm.tsum_eq]
      simp [referencePathProbability, differenceStepDistribution_apply]
    rw [tsum_increment_append n 1,referencePathProbability_append,← ih,← h1]
    simp only [hs,referencePathProbability_append]
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun z => mul_mul_mul_comm _ _ _ _

lemma difference_sum (p : PMF (LatticeSite d)) (F : PathIncrements d n → ℝ≥0∞) :
    (∑' a : PathIncrements d n, ∑' b : PathIncrements d n,
      referencePathProbability p a * referencePathProbability p b * F (a-b)) =
      ∑' c : PathIncrements d n, referencePathProbability (differenceStepDistribution p) c * F c := by
  calc
    _ = ∑' a : PathIncrements d n, ∑' c : PathIncrements d n,
      referencePathProbability p a * referencePathProbability p (a-c) * F c := by
        apply tsum_congr
        intro a
        rw [← (Equiv.subLeft a).tsum_eq]
        simp only [Equiv.subLeft_apply, sub_sub_cancel]
    _ = _ := by
      rw [ENNReal.tsum_comm]
      simp_rw [ENNReal.tsum_mul_right,difference_mass]

lemma eq_at_time (a b : PathIncrements d n) (j : Set.Icc 0 n) :
    pathPosition 0 n 0 a j = pathPosition 0 n 0 b j ↔ incrementPrefixSum (a-b) j.val = 0 := by
  simp only [pathPosition_eq_incrementPrefixSum,Nat.sub_zero,zero_add,incrementPrefixSum,
    Pi.sub_apply, ← Finset.sum_filter, Finset.sum_sub_distrib, sub_eq_zero]

lemma count_difference (a b : PathIncrements d n) :
    pathCollisionLocalTime n a b = visits (a-b) n := by
  unfold pathCollisionLocalTime visits
  simp only [eq_at_time]
  rw [← Fin.sum_univ_eq_sum_range]

theorem C2 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (n : ℕ),
  referenceWalkFirstReturnProbability (differenceStepDistribution p) n =
    ∑' a : PathIncrements d n, ∑' b : PathIncrements d n,
      if 0 < n ∧
        pathPosition 0 n 0 a ⟨n, Nat.zero_le _, le_rfl⟩ =
          pathPosition 0 n 0 b ⟨n, Nat.zero_le _, le_rfl⟩ ∧
        pathCollisionLocalTime n a b = 1
      then referencePathProbability p a * referencePathProbability p b else 0
) := by
  intro d p n
  cases n with
  | zero => simp [referenceWalkFirstReturnProbability]
  | succ n =>
    rw [firstVisit_mass]
    let F (c : PathIncrements d (n+1)) : ℝ≥0∞ := if firstVisit c n then 1 else 0
    calc
      _ = ∑' a, ∑' b, referencePathProbability p a * referencePathProbability p b * F (a-b) := by
        rw [difference_sum]
        simp only [F, mul_ite,mul_one,mul_zero]
      _ = _ := by
        simp only [Nat.succ_pos,true_and,eq_at_time,count_difference,F,firstVisit_iff,
          mul_ite,mul_one,mul_zero]

lemma count_test (p : PMF (LatticeSite d)) (n : ℕ) (A : ℕ → Prop) [DecidablePred A] :
    (∑' a : PathIncrements d n, ∑' b : PathIncrements d n,
      if A (pathCollisionLocalTime n a b) then referencePathProbability p a *
        referencePathProbability p b else 0) =
      walkSum (differenceStepDistribution p) n (fun k _ => if A k then 1 else 0) := by
  have e := difference_sum p (fun a : PathIncrements d n =>
    if A (visits a n) then 1 else 0)
  simpa only [count_difference,walkSum,mul_ite,mul_one,mul_zero] using e

lemma meet_eq (p : PMF (LatticeSite d)) :
    referenceWalkMeetingProbability p = referenceWalkReturnProbability (differenceStepDistribution p) := by
  rw [prob_return_sup]
  exact iSup_congr fun n => count_test p n (fun k => 0 < k)

theorem C3 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)),
  0 < referenceWalkMeetingProbability p ∧
  referenceWalkMeetingProbability p ≤ 1 ∧
  referenceWalkMeetingProbability p = referenceWalkReturnProbability (differenceStepDistribution p)
) := by
  intro d p
  rw [meet_eq]
  refine ⟨?_, (C1 _).1, rfl⟩
  have h1 : 0 < differenceStepDistribution p 0 := by
    obtain ⟨x,hx⟩ := p.support_nonempty
    rw [differenceStepDistribution_apply]
    apply lt_of_lt_of_le _ (ENNReal.le_tsum x)
    rw [sub_zero]
    exact pos_iff_ne_zero.mpr (mul_ne_zero (p.mem_support_iff _ |>.mp hx) (p.mem_support_iff _ |>.mp hx))
  unfold referenceWalkReturnProbability
  apply lt_of_lt_of_le _ (ENNReal.le_tsum 1)
  rw [firstVisit_mass _ 0]
  apply lt_of_lt_of_le _ (ENNReal.le_tsum (0 : PathIncrements d 1))
  simpa [firstVisit, incrementPrefixSum, referencePathProbability] using h1

lemma exact_count (p : PMF (LatticeSite d)) (k n : ℕ) :
    walkSum p n (fun r _ => if r = k then 1 else 0) = hitTail p k n - hitTail p (k+1) n := by
  have he : hitTail p k n = walkSum p n (fun r _ => if r = k then 1 else 0) + hitTail p (k+1) n := by
    unfold hitTail walkSum
    rw [← ENNReal.tsum_add]
    refine tsum_congr fun a => ?_
    dsimp only
    split_ifs <;> first | omega | simp
  rw [he, ENNReal.add_sub_cancel_right (ne_of_lt (lt_of_le_of_lt (hitTail_le_one p _ _) ENNReal.one_lt_top))]

theorem C5 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (k : ℕ),
  Tendsto (fun n : ℕ =>
    ∑' a : PathIncrements d n, ∑' b : PathIncrements d n,
      if k ≤ pathCollisionLocalTime n a b
      then referencePathProbability p a * referencePathProbability p b else 0)
    atTop (𝓝 (referenceWalkMeetingProbability p ^ k)) ∧
  Tendsto (fun n : ℕ =>
    ∑' a : PathIncrements d n, ∑' b : PathIncrements d n,
      if pathCollisionLocalTime n a b = k
      then referencePathProbability p a * referencePathProbability p b else 0)
    atTop (𝓝 (referenceWalkMeetingProbability p ^ k * (1 - referenceWalkMeetingProbability p)))
) := by
  intro d p k
  have ht (j : ℕ) : Tendsto (hitTail (differenceStepDistribution p) j) atTop
      (𝓝 (referenceWalkMeetingProbability p ^ j)) := by
    rw [meet_eq, ← hitTail_sup]
    exact tendsto_atTop_iSup (hitTail_mono _ _)
  constructor
  · simp only [count_test p _ (fun r => k ≤ r)]
    exact ht k
  · have ne : referenceWalkMeetingProbability p ^ k ≠ ∞ :=
      ENNReal.pow_ne_top (lt_of_le_of_lt (C3 p).2.1 ENNReal.one_lt_top).ne
    have h := (ENNReal.tendsto_sub (a := referenceWalkMeetingProbability p ^ k)
      (b := referenceWalkMeetingProbability p ^ (k+1)) (.inl ne)).comp
        ((ht k).prodMk_nhds (ht (k+1)))
    rw [ENNReal.mul_sub (fun _ _ => ne), mul_one, ← pow_succ]
    refine h.congr' (Eventually.of_forall fun n => ?_)
    dsimp only [Function.comp_apply]
    rw [count_test p n (fun r => r = k),exact_count]

end
end DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs
