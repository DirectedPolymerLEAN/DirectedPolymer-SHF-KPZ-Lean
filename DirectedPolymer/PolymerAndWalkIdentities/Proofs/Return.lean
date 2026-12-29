module
public import DirectedPolymer.PolymerAndWalkIdentities.D1
public import DirectedPolymer.PolymerAndWalkIdentities.D2
public import DirectedPolymer.PolymerAndWalkIdentities.D3
public import DirectedPolymer.PolymerAndWalkIdentities.D4
public import DirectedPolymer.PolymerAndWalkIdentities.D5
public import DirectedPolymer.PolymerAndWalkIdentities.D6
public import DirectedPolymer.PolymerAndWalkIdentities.D7
public import DirectedPolymer.CollisionSecondMoments.WalkRenewal
public import DirectedPolymer.ReferenceWalkEstimates.Proofs.WalkIdentities
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs
@[expose] public section

open CollisionSecondMoments
variable {d : ℕ+} {n : ℕ}

noncomputable def visits (a : PathIncrements d n) (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, if incrementPrefixSum a (j+1) = 0 then 1 else 0

def firstVisit (a : PathIncrements d n) (j : ℕ) : Prop :=
  incrementPrefixSum a (j+1) = 0 ∧ ∀ i < j, incrementPrefixSum a (i+1) ≠ 0

lemma visits_zero (a : PathIncrements d n) (m : ℕ) :
    visits a m = 0 ↔ ∀ i < m, incrementPrefixSum a (i+1) ≠ 0 := by
  simp [visits]

lemma firstVisit_iff (a : PathIncrements d n) (j : ℕ) :
    firstVisit a j ↔ incrementPrefixSum a (j+1) = 0 ∧ visits a (j+1) = 1 := by
  unfold firstVisit
  rw [← visits_zero]
  by_cases h : incrementPrefixSum a (j+1) = 0
  · unfold visits
    rw [Finset.sum_range_succ]
    simp [h]
  · simp [h]

lemma firstVisit_unique (a : PathIncrements d n) {i j : ℕ}
    (hi : firstVisit a i) (hj : firstVisit a j) : i = j := by
  exact le_antisymm (le_of_not_gt fun h => hi.2 j h hj.1) (le_of_not_gt fun h => hj.2 i h hi.1)

lemma sum_firstVisit (a : PathIncrements d n) (r : ℝ≥0∞) :
    (∑ j ∈ Finset.range n, if firstVisit a j then r else 0) =
    if 0 < visits a n then r else 0 := by
  by_cases h : visits a n = 0
  · rw [h, ite_eq_right (lt_irrefl _)]
    apply Finset.sum_eq_zero
    exact fun i hi => ite_eq_right fun f =>
      (visits_zero a n).mp h i (Finset.mem_range.mp hi) f.1
  rw [ite_eq_left (Nat.pos_of_ne_zero h)]
  rw [visits_zero] at h
  push Not at h
  let i := Nat.find h
  have hi : firstVisit a i :=
    ⟨(Nat.find_spec h).2, fun j hj hj0 =>
      (Nat.find_min h hj) ⟨hj.trans (Nat.find_spec h).1,hj0⟩⟩
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (Nat.find_spec h).1)
    (fun j _ hji => ite_eq_right fun f => hji (firstVisit_unique a f hi)), ite_eq_left hi]

lemma firstVisit_mass (p : PMF (LatticeSite d)) (j : ℕ) :
    referenceWalkFirstReturnProbability p (j+1) =
      ∑' a : PathIncrements d (j+1), if firstVisit a j then referencePathProbability p a else 0 := by
  unfold referenceWalkFirstReturnProbability
  apply tsum_congr
  intro a
  simp only [pathPosition_eq_incrementPrefixSum, Nat.sub_zero, zero_add, Nat.succ_pos,
    true_and, firstVisit]
  congr 1
  apply propext
  refine and_congr_right fun _ => ⟨fun h i hi => ?_, fun h i hi hi' => ?_⟩
  · exact h ⟨i+1, by omega, by omega⟩ (by simp) (by simp [hi])
  · simpa only [Nat.sub_add_cancel hi] using h (i.val-1) (by omega)

lemma firstVisit_cut {j m : ℕ} (a : PathIncrements d (j+1)) (b : PathIncrements d m) :
    firstVisit (Fin.append a b) j ↔ firstVisit a j := by
  unfold firstVisit
  rw [incrementPrefixSum_append_left a b le_rfl]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun h => ?_
  rw [incrementPrefixSum_append_left a b (show i+1 ≤ j+1 by omega)]

lemma visits_append {j m : ℕ} (a : PathIncrements d (j+1)) (b : PathIncrements d m)
    (h : firstVisit a j) :
    visits (Fin.append a b) (j+1+m) = 1 + visits b m ∧
    incrementPrefixSum (Fin.append a b) (j+1+m) = incrementPrefixSum b m := by
  have ha := h.1
  rw [incrementPrefixSum_length] at ha
  constructor
  · conv => rhs; lhs; rw [← ((firstVisit_iff a j).mp h).2]
    unfold visits
    rw [Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [incrementPrefixSum_append_left a b (Finset.mem_range.mp hi)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.add_assoc (j+1) i 1, incrementPrefixSum_append_right, ha, zero_add]
  · rw [incrementPrefixSum_append_right, ha, zero_add]

noncomputable def walkSum (p : PMF (LatticeSite d)) (n : ℕ)
    (F : ℕ → LatticeSite d → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' a : PathIncrements d n, referencePathProbability p a *
    F (visits a n) (incrementPrefixSum a n)

lemma walkSum_at_first (p : PMF (LatticeSite d)) (F : ℕ → LatticeSite d → ℝ≥0∞)
    {j n : ℕ} (h : j < n) :
    (∑' a : PathIncrements d n, if firstVisit a j then referencePathProbability p a *
       F (visits a n) (incrementPrefixSum a n) else 0) =
     referenceWalkFirstReturnProbability p (j+1) * walkSum p (n-(j+1)) (fun k => F (1+k)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, tsum_increment_append, firstVisit_mass, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro a
  simp only [firstVisit_cut]
  by_cases ha : firstVisit a j
  · simp only [ite_eq_left ha]
    unfold walkSum
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun b => ?_
    rw [(visits_append a b ha).1, (visits_append a b ha).2,
        referencePathProbability_append, mul_assoc]
  · simp [ha]

lemma walkSum_renewal (p : PMF (LatticeSite d)) (n : ℕ)
    (F : ℕ → LatticeSite d → ℝ≥0∞)
    (h : ∀ a : PathIncrements d n, visits a n = 0 → F 0 (incrementPrefixSum a n) = 0) :
    walkSum p n F = ∑ j ∈ Finset.range n,
      referenceWalkFirstReturnProbability p (j+1) *
        walkSum p (n-(j+1)) (fun k => F (1+k)) := by
  let G (a : PathIncrements d n) (j : ℕ) :=
    if firstVisit a j then referencePathProbability p a *
      F (visits a n) (incrementPrefixSum a n) else 0
  calc
    _ = ∑' a, ∑ j ∈ Finset.range n, G a j := by
      refine tsum_congr fun a => ?_
      unfold G
      rw [sum_firstVisit]
      by_cases he : visits a n = 0
      · simp [he,h a he]
      · rw [ite_eq_left (Nat.pos_of_ne_zero he)]
    _ = ∑ j ∈ Finset.range n, ∑' a, G a j := by
      have aux {α : Type} (f : α → ℕ → ℝ≥0∞) (m : ℕ) :
          (∑' a, ∑ i ∈ Finset.range m, f a i) = ∑ i ∈ Finset.range m, ∑' a, f a i := by
        induction m with
        | zero => simp
        | succ m ih => simp only [Finset.sum_range_succ, ENNReal.tsum_add, ih]
      exact aux G _
    _ = _ := Finset.sum_congr rfl fun j hj => walkSum_at_first p F (Finset.mem_range.mp hj)

noncomputable def hitTail (p : PMF (LatticeSite d)) (k n : ℕ) : ℝ≥0∞ :=
  walkSum p n fun r _ => if k ≤ r then 1 else 0

lemma hitTail_le_one (p : PMF (LatticeSite d)) (k n : ℕ) : hitTail p k n ≤ 1 := by
  rw [← referencePathProbability_total p n]
  refine ENNReal.tsum_le_tsum fun a => ?_
  dsimp only
  split <;> simp

@[simp] lemma hitTail_zero (p : PMF (LatticeSite d)) (n : ℕ) : hitTail p 0 n = 1 := by
  simp [hitTail, walkSum, referencePathProbability_total]

lemma hitTail_succ (p : PMF (LatticeSite d)) (k n : ℕ) :
    hitTail p (k+1) n =
      ∑ j ∈ Finset.range n, referenceWalkFirstReturnProbability p (j+1) *
        hitTail p k (n-(j+1)) := by
  unfold hitTail
  rw [walkSum_renewal p n _ (by simp)]
  simp only [add_comm 1, Nat.add_le_add_iff_right]

lemma prob_return (p : PMF (LatticeSite d)) :
    referenceWalkReturnProbability p = ∑' j : ℕ, referenceWalkFirstReturnProbability p (j+1) := by
  have h : referenceWalkFirstReturnProbability p 0 = 0 := by
    simp [referenceWalkFirstReturnProbability]
  unfold referenceWalkReturnProbability
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
  apply le_antisymm
  · refine iSup_le fun n => ?_
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ',h,add_zero]
      exact le_iSup (fun m => ∑ j ∈ Finset.range m, referenceWalkFirstReturnProbability p (j+1)) n
  · refine iSup_le fun n => le_iSup_of_le (n+1) ?_
    rw [Finset.sum_range_succ', h, add_zero]

lemma prob_return_sup (p : PMF (LatticeSite d)) :
    referenceWalkReturnProbability p = ⨆ n : ℕ, hitTail p 1 n := by
  rw [prob_return, ENNReal.tsum_eq_iSup_nat]
  apply iSup_congr
  intro n
  rw [hitTail_succ p 0]
  simp

lemma occupation (p : PMF (LatticeSite d)) (n : ℕ) :
    referenceWalkTransitionProbability p 0 n (Nat.zero_le _) 0 0 =
      walkSum p n (fun _ z => if z = 0 then 1 else 0) := by
  simp only [referenceWalkTransitionProbability, walkSum, pathPosition_eq_incrementPrefixSum,
    Nat.sub_zero, zero_add, mul_ite, mul_one, mul_zero]

theorem C1 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)),
  referenceWalkReturnProbability p ≤ 1 ∧
  ∀ n : ℕ, referenceWalkTransitionProbability p 0 (n+1) (Nat.zero_le _) 0 0 =
    ∑ j ∈ Finset.range (n+1), referenceWalkFirstReturnProbability p (j+1) *
      referenceWalkTransitionProbability p 0 (n-j) (Nat.zero_le _) 0 0
) := by
  intro d p
  constructor
  · rw [prob_return_sup]
    exact iSup_le (hitTail_le_one p 1)
  intro n
  rw [occupation, walkSum_renewal]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [occupation,Nat.add_sub_add_right]
  · intro a h
    have hz := (visits_zero a _).mp h n (by omega)
    exact ite_eq_right hz

lemma hitTail_mono (p : PMF (LatticeSite d)) (k : ℕ) : Monotone (hitTail p k) := by
  induction k with
  | zero => intro n m _; simp
  | succ k ih =>
    intro n m h
    rw [hitTail_succ,hitTail_succ]
    refine le_trans (Finset.sum_le_sum (s := Finset.range n)
      (fun i _ => mul_le_mul_right (ih (Nat.sub_le_sub_right h (i+1)))
        (referenceWalkFirstReturnProbability p (i+1)))) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ => zero_le)

lemma hitTail_sup (p : PMF (LatticeSite d)) (k : ℕ) :
    (⨆ n, hitTail p k n) = referenceWalkReturnProbability p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← ih]
    conv => rhs; lhs; rw [prob_return, ENNReal.tsum_eq_iSup_nat]
    rw [ENNReal.iSup_mul]
    apply le_antisymm
    · apply iSup_le
      intro n
      refine le_iSup_of_le n ?_
      rw [hitTail_succ, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul_right (le_iSup (hitTail p k) _) _
    · apply iSup_le
      intro m
      rw [ENNReal.mul_iSup]
      apply iSup_le
      intro n
      refine le_iSup_of_le (m+n) ?_
      rw [hitTail_succ, Finset.sum_mul]
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_add_right m n)) (fun _ _ _ => zero_le))
      refine Finset.sum_le_sum fun j hj => ?_
      have := Finset.mem_range.mp hj
      exact mul_le_mul_right (hitTail_mono p k (show n ≤ m+n-(j+1) by omega)) _

end
end DirectedPolymer.Internal.PolymerAndWalkIdentities.Proofs
