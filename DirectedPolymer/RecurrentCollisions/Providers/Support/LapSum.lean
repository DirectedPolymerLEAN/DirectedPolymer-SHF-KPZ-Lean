module
public import DirectedPolymer.RecurrentCollisions.ReferenceWalkCollisionLocalTimeLaplaceTransform
public import DirectedPolymer.RecurrentCollisions.Providers.Support.LapProduct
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
variable {d : ℕ+} (p : PMF (LatticeSite d))

lemma confluence (n : ℕ) :
    pairMean p n (fun a c => ENNReal.ofReal (visit a c n)) =
    referenceWalkCollisionProbability p n := by
  rw [collision_probability_prefix]
  simp only [pairMean,visit,apply_ite ENNReal.ofReal,ENNReal.ofReal_zero,ENNReal.ofReal_one]

lemma collision_one (n : ℕ) : referenceWalkCollisionProbability p n ≤ 1 := by
  rw [← confluence, ← pairMean_const p n 1]
  exact pair_mono p fun a c => by unfold visit; split <;> simp

lemma selected_tail (m l : ℕ) (b : ℝ) :
    HasSum (fun z : PathIncrements d (m+l) × PathIncrements d (m+l) =>
      (referencePathProbability p z.1).toReal * (referencePathProbability p z.2).toReal *
        (visit z.1 z.2 m * remainderWeight b z.1 z.2 m))
      ((referenceWalkCollisionProbability p m).toReal *
       referenceWalkCollisionLocalTimeLaplaceTransform p l b) := by
  obtain ⟨hn,_,he⟩ := expo_mean p l b
  rw [← he, ← ENNReal.toReal_mul]
  apply pair_sum p _ (fun a c => visit_tail_nn b a c m)
    _ (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (collision_one p m)) hn)
  rw [← confluence]
  apply pair_cut
  intro a c x y
  rw [tail_cut,ENNReal.ofReal_mul (show 0 ≤ visit a c m from by unfold visit; split <;> simp)]

lemma laplace_sum (n : ℕ) (b : ℝ) :
    HasSum (fun z : PathIncrements d n × PathIncrements d n =>
      (referencePathProbability p z.1).toReal * (referencePathProbability p z.2).toReal *
      expo b z.1 z.2) (referenceWalkCollisionLocalTimeLaplaceTransform p n b) := by
  obtain ⟨hn,_,he⟩ := expo_mean p n b
  rw [← he]
  exact pair_sum p (expo b) (fun _ _ => (Real.exp_pos _).le) _ hn rfl

lemma laplace_zero (n : ℕ) : referenceWalkCollisionLocalTimeLaplaceTransform p n 0 = 1 := by
  rw [← (expo_mean p n 0).2.2]
  simp only [expo,neg_zero,zero_mul,Real.exp_zero,pairMean_const,ENNReal.ofReal_one,ENNReal.toReal_one]

lemma laplace_eq (n : ℕ) (b : ℝ) :
    1 - referenceWalkCollisionLocalTimeLaplaceTransform p n b = (1 - Real.exp (-b)) *
      ∑ j ∈ Finset.range n, (referenceWalkCollisionProbability p (j+1)).toReal *
        referenceWalkCollisionLocalTimeLaplaceTransform p (n-(j+1)) b := by
  let u := fun z : PathIncrements d n × PathIncrements d n =>
    (referencePathProbability p z.1).toReal * (referencePathProbability p z.2).toReal
  have h0 : HasSum u 1 := by
    simpa only [u,laplace_zero,expo,neg_zero,zero_mul,Real.exp_zero,mul_one] using laplace_sum p n 0
  let F := fun (j : Fin n) (z : PathIncrements d n × PathIncrements d n) =>
    u z * (visit z.1 z.2 (j.val+1) * remainderWeight b z.1 z.2 (j.val+1))
  have hh (j : Fin n) (_ : j ∈ Finset.univ) :
      HasSum (F j) ((referenceWalkCollisionProbability p (j.val+1)).toReal *
        referenceWalkCollisionLocalTimeLaplaceTransform p (n-(j.val+1)) b) := by
    have ha := selected_tail p (j.val+1) (n-(j.val+1)) b
    rw [Nat.add_sub_of_le (Nat.succ_le_of_lt j.isLt)] at ha
    exact ha
  rw [← Fin.sum_univ_eq_sum_range (fun j => (referenceWalkCollisionProbability p (j+1)).toReal *
        referenceWalkCollisionLocalTimeLaplaceTransform p (n-(j+1)) b)]
  apply (h0.sub (laplace_sum p n b)).unique
  convert (hasSum_sum hh).mul_left (1 - Real.exp (-b)) using 1
  funext z
  change u z - u z * expo b z.1 z.2 = _
  unfold F
  rw [← Finset.mul_sum, mul_left_comm, ← visit_expand]
  ring

end
end DirectedPolymer.Internal.RecurrentCollisions.Proofs
