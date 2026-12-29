module
public import DirectedPolymer.PolymerAndWalkIdentities.D1
public import DirectedPolymer.PolymerAndWalkIdentities.D2
public import DirectedPolymer.PolymerAndWalkIdentities.D3
public import DirectedPolymer.PolymerAndWalkIdentities.D4
public import DirectedPolymer.PolymerAndWalkIdentities.D5
public import DirectedPolymer.PolymerAndWalkIdentities.D6
public import DirectedPolymer.PolymerAndWalkIdentities.D7
public import DirectedPolymer.PolymerAndWalkIdentities.Proofs.Difference
public import DirectedPolymer.Frozen.ReferenceWalkEstimates.CollisionDifferenceReturn
public import DirectedPolymer.Frozen.ReferenceWalkEstimates.SimpleSymmetricCollisionReturn
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs
@[expose] public section

variable {d : ℕ+} {n : ℕ}

noncomputable def returnAt (p : PMF (LatticeSite d)) (n : ℕ) : ℝ≥0∞ :=
  referenceWalkTransitionProbability p 0 n (Nat.zero_le _) 0 0

lemma shorter (p : PMF (LatticeSite d)) {j n : ℕ} (h : j ≤ n) :
    returnAt p j =
      ∑' a : PathIncrements d n, referencePathProbability p a *
        (if incrementPrefixSum a j = 0 then 1 else 0) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [returnAt,occupation,tsum_increment_append]
  unfold walkSum
  simp only [incrementPrefixSum_append_left _ _ le_rfl,referencePathProbability_append,
    ENNReal.tsum_mul_right,ENNReal.tsum_mul_left,referencePathProbability_total,mul_one]

lemma threshold_count (t n : ℕ) (h : t ≤ n) :
    (∑ k ∈ Finset.range n, if k+1 ≤ t then (1 : ℝ≥0∞) else 0) = t := by
  have e : (Finset.range n).filter (fun k => k+1 ≤ t) = Finset.range t := by
    ext i; simp; omega
  rw [← Finset.sum_filter, e]
  simp

lemma visits_le (a : PathIncrements d n) : visits a n ≤ n := by
  unfold visits
  calc
    _ ≤ ∑ _i ∈ Finset.range n, 1 := Finset.sum_le_sum fun _ _ => by split <;> simp
    _ = n := by simp

lemma tsum_fin (n : ℕ) (F : PathIncrements d n → ℕ → ℝ≥0∞) :
    (∑ i ∈ Finset.range n, ∑' a, F a i) = ∑' a, ∑ i ∈ Finset.range n, F a i := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [← Fin.sum_univ_eq_sum_range (fun i => F _ i)]
  exact (CollisionSecondMoments.tsum_finite_sum (fun a (i : Fin n) => F a i.val)).symm

lemma truncated_green (p : PMF (LatticeSite d)) (n : ℕ) :
    (∑ j ∈ Finset.range n, returnAt p (j+1)) = ∑ k ∈ Finset.range n, hitTail p (k+1) n := by
  let F (a : PathIncrements d n) (i : ℕ) := referencePathProbability p a *
        (if incrementPrefixSum a (i+1) = 0 then (1:ℝ≥0∞) else 0)
  have he : (∑ j ∈ Finset.range n, returnAt p (j+1)) = ∑ j ∈ Finset.range n, ∑' a, F a j :=
    Finset.sum_congr rfl fun _ h => shorter p (Finset.mem_range.mp h)
  rw [he, tsum_fin n F]
  unfold hitTail walkSum
  rw [tsum_fin n (fun a k => referencePathProbability p a *
    (if k+1 ≤ visits a n then 1 else 0))]
  refine tsum_congr fun a => ?_
  unfold F
  rw [← Finset.mul_sum, ← Finset.mul_sum,threshold_count _ _ (visits_le a)]
  simp only [visits,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

lemma green_tails (p : PMF (LatticeSite d)) :
    (∑' j : ℕ, returnAt p (j+1)) = ∑' k : ℕ, referenceWalkReturnProbability p ^ (k+1) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
  simp_rw [truncated_green]
  apply le_antisymm
  · refine iSup_le fun n => le_iSup_of_le n (Finset.sum_le_sum fun k _ => ?_)
    rw [← hitTail_sup]
    exact le_iSup (hitTail p (k+1)) n
  · apply iSup_le
    intro m
    have h : Tendsto (fun n => ∑ k ∈ Finset.range m, hitTail p (k+1) n)
        atTop (𝓝 (∑ k ∈ Finset.range m, referenceWalkReturnProbability p ^ (k+1))) := by
      refine tendsto_finsetSum _ fun i _ => ?_
      rw [← hitTail_sup]
      exact tendsto_atTop_iSup (hitTail_mono p _)
    apply le_of_tendsto h
    filter_upwards [eventually_ge_atTop m] with n hn
    refine le_iSup_of_le n ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun _ _ _ => zero_le

lemma green_all (p : PMF (LatticeSite d)) :
    (∑' j : ℕ, returnAt p j) = (1-referenceWalkReturnProbability p)⁻¹ := by
  rw [← ENNReal.tsum_geometric,tsum_eq_zero_add' ENNReal.summable,
    tsum_eq_zero_add' (f := fun j : ℕ => referenceWalkReturnProbability p ^ j) ENNReal.summable,
    green_tails, pow_zero]
  simp [returnAt,referenceWalkTransitionProbability,pathPosition,referencePathProbability]

theorem C7 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)),
  referenceWalkCollisionGreenFunction p =
    referenceWalkMeetingProbability p / (1 - referenceWalkMeetingProbability p) ∧
  (referenceWalkCollisionGreenFunction p < ∞ ↔ referenceWalkMeetingProbability p < 1)
) := by
  intro d p
  have hp := C3 p
  have hg : referenceWalkCollisionGreenFunction p =
      referenceWalkMeetingProbability p / (1 - referenceWalkMeetingProbability p) := by
    rw [referenceWalkCollisionGreenFunction, tsum_pnat_eq_tsum_succ, meet_eq]
    simp_rw [referenceWalkCollisionProbability_eq_difference_return_probability]
    change (∑' j : ℕ, returnAt (differenceStepDistribution p) (j+1)) = _
    rw [green_tails, ENNReal.tsum_geometric_add_one,div_eq_mul_inv]
  refine ⟨hg,?_⟩
  rw [hg]
  by_cases h : referenceWalkMeetingProbability p = 1
  · simp [h]
  · have lt := lt_of_le_of_ne hp.2.1 h
    exact iff_of_true (ENNReal.div_lt_top (lt.trans ENNReal.one_lt_top).ne
      (tsub_pos_of_lt lt).ne') lt

lemma simple_parity (d : ℕ+) (a : LatticeSite d)
    (h : simpleSymmetricStepDistribution d a ≠ 0) :
    (∑ i, (a i : ZMod 2)) = 1 := by
  have hn : ∑ i, (a i).natAbs = 1 := by
    by_contra hh
    exact h (by simp [simpleSymmetricStepDistribution, PMF.ofFinset_apply, hh])
  have he (z : ℤ) : (z : ZMod 2) = (z.natAbs : ZMod 2) := by
    have neg (x : ZMod 2) : -x = x := by revert x; decide
    rcases Int.natAbs_eq z with hz | hz
    · exact (congrArg (fun v : ℤ => (v : ZMod 2)) hz).trans (by simp)
    · exact (congrArg (fun v : ℤ => (v : ZMod 2)) hz).trans (by simp [neg])
  rw [← Nat.cast_one (R := ZMod 2), ← hn, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => he _

lemma simple_return_even (d : ℕ+) (n : ℕ)
    (hn : returnAt (simpleSymmetricStepDistribution d) n ≠ 0) : 2 ∣ n := by
  by_contra hh
  apply hn
  rw [returnAt,occupation,walkSum, ENNReal.tsum_eq_zero]
  intro a
  by_cases he : incrementPrefixSum a n = 0
  · by_cases hm : referencePathProbability (simpleSymmetricStepDistribution d) a = 0
    · simp [hm]
    exfalso
    have ht (j : Fin n) : simpleSymmetricStepDistribution d (a j) ≠ 0 := by
      intro h
      exact hm (Finset.prod_eq_zero (Finset.mem_univ j) h)
    rw [incrementPrefixSum_length] at he
    apply hh
    rw [← ZMod.natCast_eq_zero_iff]
    calc
      (n : ZMod 2) = ∑ _ : Fin n, (1 : ZMod 2) := by simp
      _ = ∑ j : Fin n, ∑ i, (a j i : ZMod 2) :=
        Finset.sum_congr rfl fun j _ => (simple_parity d (a j) (ht j)).symm
      _ = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hi := congrFun he i
        simp only [Finset.sum_apply,Pi.zero_apply] at hi
        rw [← Int.cast_sum,hi,Int.cast_zero]
  · simp [he]

theorem C4 : (
∀ d : ℕ+,
  referenceWalkMeetingProbability (simpleSymmetricStepDistribution d) =
    referenceWalkReturnProbability (simpleSymmetricStepDistribution d)
) := by
  intro d
  let p := simpleSymmetricStepDistribution d
  have he : (∑' j : ℕ, returnAt (differenceStepDistribution p) j) = ∑' j : ℕ, returnAt p j := by
    calc
      _ = ∑' j : ℕ, returnAt p (2*j) := by
        apply tsum_congr
        intro j
        exact (referenceWalkCollisionProbability_eq_difference_return_probability p j).symm.trans
          (referenceWalkCollisionProbability_simpleSymmetric_eq_return_probability d j)
      _ = _ := by
        have hi : Function.Injective (fun j : ℕ => 2*j) := by intro i j e; dsimp at e; omega
        refine hi.tsum_eq fun i h => ?_
        obtain ⟨k,hk⟩ := simple_return_even d i h
        exact ⟨k,hk.symm⟩
  rw [green_all,green_all] at he
  rw [meet_eq]
  exact (ENNReal.sub_right_inj ENNReal.one_ne_top (C1 _).1 (C1 _).1).mp
    (inv_injective he)

end
end DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs
