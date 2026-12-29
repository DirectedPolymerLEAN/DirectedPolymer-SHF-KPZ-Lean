module
public import DirectedPolymer.EntropyCriteria.DisorderMassAtEssentialSupremum
public import DirectedPolymer.RandomEnvironment.Proofs.FirstMoments
public import DirectedPolymer.RandomEnvironment.SpineEnvironment
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.EntropyCriteria.Proofs
public section

/-- Keep the selected path alone in the partition sum, as in Viveros,
Proposition 3.2. The weight at each arrival uses the replacement variable
at that arrival time. A lower bound for its logarithm suffices. -/
lemma spine_single_path {d : ℕ+} (p : PMF (LatticeSite d)) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (β : ℝ)
    (e : Integrable (fun r : ℝ => Real.exp (β * r)) ν) (x : LatticeSite d)
    (f : ℝ → ℝ) (hf : ∀ r, f r ≤ β * r - cgf id ν β)
    (z : ℕ → LatticeSite d) (hz : ∀ i, p (z i) ≠ 0) (ξ : ℕ+ → ℝ)
    (w : ℕ+ × LatticeSite d → ℝ) (N : ℕ) :
    ENNReal.ofReal (Real.exp
      ((∑ i ∈ Finset.range N, Real.log (p (z i)).toReal) +
       (∑ i ∈ Finset.range N, f (ξ ⟨i+1, Nat.succ_pos i⟩)))) ≤
      normalizedPointToPlanePartitionFunction p ν β e
        (spineEnvironment 0 N (Nat.zero_le _) x (fun i => z i.val) w ξ)
        0 N (Nat.zero_le _) x := by
  let a : PathIncrements d (N - 0) := fun i => z i.val
  let Y := spineEnvironment 0 N (Nat.zero_le _) x a w ξ
  rw [normalized_pointToPlane_eq, pointToPlanePartitionFunction_eq_tsum]
  refine le_trans ?_ (ENNReal.le_tsum a)
  rw [unnormalizedPolymerWeight, referencePathProbability, normalized_pathWeight_eq_prod,
    Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply mul_le_mul'
  · rw [← Fin.sum_univ_eq_sum_range, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]
    exact le_of_eq (Finset.prod_congr rfl fun i _ => by
      rw [Real.exp_log (ENNReal.toReal_pos (hz _) (p.apply_ne_top _)),
        ENNReal.ofReal_toReal (p.apply_ne_top _)])
  · rw [← Fin.sum_univ_eq_sum_range, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le)]
    apply Finset.prod_le_prod
    intro i _
    have hm : pathArrival 0 N (Nat.zero_le _) x a i ∈ spineSites 0 N (Nat.zero_le _) x a :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have he : Y (pathArrival 0 N (Nat.zero_le _) x a i) = ξ ⟨i.val+1, Nat.succ_pos _⟩ := by
      unfold Y spineEnvironment
      rw [ite_eq_left hm]
      simp [pathArrival]
    change _ ≤ ENNReal.ofReal (Real.exp
      (β * Y (pathArrival 0 N (Nat.zero_le _) x a i) - cgf id ν β))
    rw [he]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hf _))

end
end DirectedPolymer.Internal.EntropyCriteria.Proofs
