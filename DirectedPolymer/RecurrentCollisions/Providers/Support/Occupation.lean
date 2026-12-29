module
public import DirectedPolymer.RecurrentCollisions.ReferenceWalkCollisionLocalTimeLaplaceTransform
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.RecurrentCollisions.Proofs
public section

variable {α ι : Type*} (w : α → ℝ) (S : α → Finset ι)

@[expose] noncomputable def hit (i : ι) (a : α) : ℝ := if i ∈ S a then 1 else 0
@[expose] noncomputable def probHit (i : ι) : ℝ := ∑' a, w a * hit S i a
@[expose] noncomputable def shared (F : Finset ι) (a c : α) :=
  ∑ i ∈ F, hit S i a * hit S i c
@[expose] noncomputable def meanShared (F : Finset ι) (a : α) :=
  ∑ i ∈ F, hit S i a * probHit w S i

variable {w} (hw : HasSum w 1) (hn : ∀ a, 0 ≤ w a)
include hw hn

lemma hit_sum (i : ι) : HasSum (fun a => w a * hit S i a) (probHit w S i) := by
  apply Summable.hasSum
  apply Summable.of_nonneg_of_le _ _ hw.summable
  · intro a
    unfold hit
    split <;> simp [hn]
  · intro a
    unfold hit
    split <;> simp [hn]

omit hw in
lemma hit_pos (i : ι) : 0 ≤ probHit w S i :=
  tsum_nonneg fun a => mul_nonneg (hn a) (by unfold hit; split <;> simp)

lemma weighted_shared (F : Finset ι) (a : α) :
    HasSum (fun c => w c * shared S F a c) (meanShared w S F a) := by
  have h := hasSum_sum (s := F) fun i _ => (hit_sum S hw hn i).mul_left (hit S i a)
  refine h.congr_fun fun c => ?_
  simp only [shared,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma weighted_mean (F : Finset ι) :
    HasSum (fun a => w a * meanShared w S F a) (∑ i ∈ F, (probHit w S i)^2) := by
  simp only [sq]
  have h := hasSum_sum (s := F) fun i _ => (hit_sum S hw hn i).mul_right (probHit w S i)
  refine h.congr_fun fun a => ?_
  simp only [meanShared, Finset.mul_sum, mul_assoc]

lemma weights_pair : HasSum (fun z : α × α => w z.1 * w z.2) 1 := by
  simpa only [one_mul] using hw.mul hw (hw.summable.mul_of_nonneg hw.summable hn hn)

omit hw hn in
lemma shared_eq (F : Finset ι) (a c : α) :
    shared S F a c = ((F ∩ (S a ∩ S c)).card : ℝ) := by
  simp [shared,hit,Finset.inter_comm,Finset.inter_left_comm]

omit hw hn in
lemma shared_bounds (F : Finset ι) (a c : α) :
    0 ≤ shared S F a c ∧ shared S F a c ≤ ((S a ∩ S c).card : ℝ) := by
  rw [shared_eq]
  exact ⟨by positivity,by exact_mod_cast Finset.card_le_card Finset.inter_subset_right⟩

lemma square_bound (F : Finset ι) {G : ℝ}
    (hG : HasSum (fun z : α × α => w z.1 * w z.2 * ((S z.1 ∩ S z.2).card : ℝ)) G) :
    ∑ i ∈ F, (probHit w S i)^2 ≤ G := by
  have hs : Summable (fun z : α × α => w z.1 * w z.2 * shared S F z.1 z.2) :=
    .of_nonneg_of_le (fun z => mul_nonneg (mul_nonneg (hn _) (hn _))
      (shared_bounds S F _ _).1)
      (fun z => mul_le_mul_of_nonneg_left (shared_bounds S F _ _).2
        (mul_nonneg (hn _) (hn _))) hG.summable
  have he := hs.hasSum.prod_fiberwise (g := fun a => w a * meanShared w S F a) (fun a => by
    simpa only [mul_assoc] using (weighted_shared S hw hn F a).mul_left (w a))
  rw [(weighted_mean S hw hn F).unique he]
  exact hasSum_le (fun z => mul_le_mul_of_nonneg_left (shared_bounds S F _ _).2
    (mul_nonneg (hn _) (hn _))) hs.hasSum hG

end
end DirectedPolymer.Internal.RecurrentCollisions.Proofs
