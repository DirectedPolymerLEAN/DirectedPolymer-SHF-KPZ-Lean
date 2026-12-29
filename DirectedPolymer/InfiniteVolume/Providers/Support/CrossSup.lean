module

public import DirectedPolymer.OverlapAndDowncrossing
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.MeasureTheory.Measure.Prod

public import DirectedPolymer.InfiniteVolume.NormalizedPointToPlanePartitionFunctionLowerLimitFrom
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerTransitionProbability
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerPrefixProbability
public import DirectedPolymer.InfiniteVolume.PolymerPrefixProbability
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

/-- Keep finitely many times after the cutoff and leave at least i steps to
the terminal time. This extends the finite-cutoff argument in the local
SharpSecondMoments walk proof to a general nonnegative array. -/
lemma meeting_tail_sup (m : ℕ) (a M : ℕ → ℝ≥0∞) (h : Monotone M) (L : ℝ≥0∞)
    (hL : (⨆ i, M i) = L) :
    (⨆ N : ℕ+, ∑ j ∈ Finset.Ico m N.val, a (j+1) * M (N.val-(j+1))) =
      L * (∑' k : ℕ+, if m < k.val then a k.val else 0) := by
  let G (b : ℕ) := ∑ j ∈ Finset.Ico m b, a (j+1)
  have he : (∑' k : ℕ+, if m < k.val then a k.val else 0) = ⨆ b, G b := by
    rw [← Equiv.pnatEquivNat.symm.tsum_eq, ENNReal.tsum_eq_iSup_nat]
    refine iSup_congr fun b => ?_
    change (∑ j ∈ Finset.range b, if m < j+1 then a (j+1) else 0) = _
    rw [← Finset.sum_filter]
    have hf : (Finset.range b).filter (fun j => m < j+1) = Finset.Ico m b := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hf]
  rw [he, mul_comm L, ← hL, ENNReal.iSup_mul]
  apply le_antisymm
  · refine iSup_le fun N => le_trans ?_ (le_iSup _ N.val)
    unfold G
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_right (le_iSup M (N.val-(j+1))) _
  · refine iSup_le fun b => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun i => le_trans ?_ (le_iSup _ (⟨i+b+1, Nat.succ_pos _⟩ : ℕ+))
    unfold G
    rw [Finset.sum_mul]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (f := fun j => a (j+1) * M (i+b+1-(j+1)))
      (Finset.Ico_subset_Ico le_rfl (show b ≤ i+b+1 by omega)))
    refine Finset.sum_le_sum fun j hj => ?_
    have hjb := (Finset.mem_Ico.mp hj).2
    exact mul_le_mul_right (h (show i ≤ i+b+1-(j+1) by omega)) _

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
