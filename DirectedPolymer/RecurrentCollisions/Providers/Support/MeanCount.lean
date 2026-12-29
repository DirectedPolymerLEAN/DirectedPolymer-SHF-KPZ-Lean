module
public import DirectedPolymer.RecurrentCollisions.ReferenceWalkCollisionLocalTimeLaplaceTransform
public import DirectedPolymer.RecurrentCollisions.Providers.Support.LapMono
public import DirectedPolymer.PolymerChaos.Providers.Support.FreeSquare
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.RecurrentCollisions.Proofs
public section

variable {d : ℕ+} (p : PMF (LatticeSite d))

lemma walk_mass (n : ℕ) :
    HasSum (fun a : PathIncrements d n => (referencePathProbability p a).toReal) 1 := by
  have h := ENNReal.hasSum_toReal ((referencePathProbability_total p n).trans_ne ENNReal.one_ne_top)
  rw [← ENNReal.tsum_toReal_eq (f := fun a : PathIncrements d n => referencePathProbability p a) (fun a => ENNReal.prod_ne_top fun i _ => p.apply_ne_top (a i)),
    referencePathProbability_total, ENNReal.toReal_one] at h
  exact h

lemma collision_time_sum (n : ℕ) :
    HasSum (fun z : PathIncrements d n × PathIncrements d n =>
      (referencePathProbability p z.1).toReal * (referencePathProbability p z.2).toReal *
      (pathCollisionLocalTime n z.1 z.2 : ℝ)) (truncatedCollisionGreenFunction p n 0 0).toReal := by
  rw [G_eq,ENNReal.toReal_sum (fun i _ => ne_top_of_le_ne_top ENNReal.one_ne_top (collision_one p _)),
    ← Fin.sum_univ_eq_sum_range (fun j => (referenceWalkCollisionProbability p (j+1)).toReal)]
  let F := fun (j : Fin n) (z : PathIncrements d n × PathIncrements d n) =>
    (referencePathProbability p z.1).toReal * (referencePathProbability p z.2).toReal *
      visit z.1 z.2 (j.val+1)
  have hh (j : Fin n) (_ : j ∈ Finset.univ) :
      HasSum (F j) (referenceWalkCollisionProbability p (j.val+1)).toReal := by
    have ha := selected_tail p (j.val+1) (n-(j.val+1)) 0
    rw [Nat.add_sub_of_le (Nat.succ_le_of_lt j.isLt)] at ha
    simpa only [F, remainderWeight,neg_zero,Real.exp_zero,sub_self,zero_mul,add_zero,
      ite_self,Finset.prod_const_one,laplace_zero,mul_one] using ha
  refine (hasSum_sum hh).congr_fun fun z => ?_
  simp only [F,visit, ← Finset.mul_sum, pathCollisionLocalTime, pathPosition_eq_incrementPrefixSum,
    Nat.sub_zero, zero_add, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,Nat.cast_zero]

lemma intersection_time {m N : ℕ} (h : m ≤ N) (x : LatticeSite d)
    (a c : PathIncrements d (N-m)) :
    letI : DecidableEq (ℕ+ × LatticeSite d) := fun i j => Classical.propDecidable (i = j)
    (spineSites m N h x a ∩ spineSites m N h x c).card = pathCollisionLocalTime (N-m) a c := by
  have he := PolymerChaos.Proofs.inter_time h x a c
  rw [← he]
  apply congrArg Finset.card
  ext j
  simp only [Finset.mem_inter]
  rfl

end
end DirectedPolymer.Internal.RecurrentCollisions.Proofs
