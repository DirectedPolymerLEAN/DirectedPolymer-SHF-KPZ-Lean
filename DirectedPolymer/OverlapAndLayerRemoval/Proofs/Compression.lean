module
public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.B2
import Mathlib.Tactic

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointOverlap
public import Mathlib.Probability.Distributions.Gaussian.Real

public import DirectedPolymer.OverlapAndLayerRemoval.WeightWithoutTimeLayer

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
@[expose] public section

/-- When the removed arrival is l+1 and the increment there is e, look one
time later and e sites further on for subsequent arrival weights. -/
def skipArrival {d : ℕ+} (l : ℕ) (e : LatticeSite d)
    (j : ℕ+ × LatticeSite d) : ℕ+ × LatticeSite d :=
  if j.1.val ≤ l then j else (⟨j.1.val+1, Nat.succ_pos _⟩, j.2 + e)

theorem skipArrival_injective {d : ℕ+} (l : ℕ) (e : LatticeSite d) :
    Function.Injective (skipArrival l e) := by
  intro i j h
  unfold skipArrival at h
  split_ifs at h with hi hj hj
  · exact h
  · have ht := congrArg (fun t : ℕ+ × LatticeSite d => t.1.val) h
    dsimp at ht
    omega
  · have ht := congrArg (fun t : ℕ+ × LatticeSite d => t.1.val) h
    dsimp at ht
    omega
  · exact Prod.ext (Subtype.ext (Nat.succ.inj (congrArg (fun t => t.1.val) h)))
      (add_right_cancel (congrArg (fun t => t.2) h))

private theorem suffix_translation {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r}) (l n : ℕ) (h : l+1 ≤ n)
    (z e : LatticeSite d) :
    pointToPlanePartitionFunction p (weightWithoutTimeLayer w ⟨l+1,Nat.succ_pos _⟩)
      (l+1) n h (z+e) =
    pointToPlanePartitionFunction p (w ∘ skipArrival l e) l (n-1)
      (Nat.le_sub_one_of_lt h) z := by
  rw [pointToPlanePartitionFunction_eq_increment_sum, pointToPlanePartitionFunction_eq_increment_sum,
    show n - (l+1) = n-1-l by omega]
  apply tsum_congr
  intro a
  unfold incrementPolymerWeight
  congr 2
  unfold incrementSiteWeight
  apply Finset.prod_congr rfl
  intro i _
  have hn : (⟨l+1+i.val+1,Nat.succ_pos _⟩ : ℕ+) ≠ ⟨l+1,Nat.succ_pos _⟩ := by
    intro he
    have hh := congrArg (fun t : ℕ+ => t.val) he
    dsimp at hh
    omega
  have ht : ¬ l + i.val + 1 ≤ l := by omega
  simp only [weightWithoutTimeLayer, Function.comp_apply, skipArrival]
  split_ifs with h₁ h₂ h₂
  · exact (hn h₁).elim
  · exact (hn h₁).elim
  · exact (ht h₂).elim
  apply congrArg (fun j => (w j).val)
  exact Prod.ext (Subtype.ext (by dsimp; omega)) (by dsimp; abel)

theorem deleted_partition_mixture {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r}) (m l n : ℕ) (hm : m ≤ l) (hn : l+1 ≤ n)
    (x : LatticeSite d) :
    pointToPlanePartitionFunction p (weightWithoutTimeLayer w ⟨l+1,Nat.succ_pos _⟩)
      m n (by omega) x =
    ∑' e, p e * pointToPlanePartitionFunction p (w ∘ skipArrival l e) m (n-1)
      (by omega) x := by
  let u := weightWithoutTimeLayer w (⟨l+1,Nat.succ_pos _⟩ : ℕ+)
  let Q := pointToPointPartitionFunction p w m l hm x
  let V := fun e z => pointToPlanePartitionFunction p (w ∘ skipArrival l e) l (n-1)
    (Nat.le_sub_one_of_lt hn) z
  have hstep (z) : pointToPlanePartitionFunction p u l n (by omega) z = ∑' e, p e * V e z := by
    rw [concatenate_pointToPlane p u l (l+1) n (Nat.le_succ l) hn,
      ← (Equiv.addLeft z).tsum_eq]
    apply tsum_congr
    intro e
    change pointToPointPartitionFunction p u l (l+1) _ z (z+e) *
      pointToPlanePartitionFunction p u (l+1) n _ (z+e) = _
    unfold u
    rw [removed_step, add_sub_cancel_left, suffix_translation]
  have hprefix (e z) : pointToPointPartitionFunction p (w ∘ skipArrival l e) m l hm x z = Q z := by
    apply point_congr_on_arrivals
    intro j _ hj
    simp [skipArrival, hj]
  rw [concatenate_pointToPlane p _ m l n hm (by omega)]
  simp_rw [removed_prefix]
  change (∑' z, Q z * pointToPlanePartitionFunction p u l n _ z) = _
  simp_rw [hstep, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro e
  rw [concatenate_pointToPlane p _ m l (n-1) hm (by omega), ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro z
  rw [hprefix, mul_left_comm]

end
end DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
