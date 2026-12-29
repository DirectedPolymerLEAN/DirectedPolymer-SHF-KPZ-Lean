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
public import DirectedPolymer.InfiniteVolume.Providers.Support.CountLimit
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

open GibbsOverlap Finset
lemma overlap_sum {d : ℕ+} (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (x : LatticeSite d) (N : ℕ+) (hf : pointToPlanePartitionFunction p w 0 N (Nat.zero_le _) x ≠ ∞)
    (v : ℕ → LatticeSite d → ℝ) (hv : ∀ k (hk : k < N.val) z,
      v k z = polymerVisitProbability p w 0 N (Nat.zero_le _) x hf ⟨k+1, Nat.zero_le _, hk⟩ z) :
    ENNReal.ofReal ((N : ℝ) * expectedIntervalOverlap p w 0 N (Nat.zero_le _) x hf 1 N
      (Nat.zero_le _) N.property le_rfl) =
      ∑ k ∈ range N.val, ∑' z, ENNReal.ofReal ((v k z) ^ 2) := by
  have hc : (Icc 1 N.val).card = N.val := by rw [Nat.card_Icc]; omega
  have hnp : (N : ℝ) ≠ 0 := by exact_mod_cast N.property.ne'
  unfold expectedIntervalOverlap
  rw [hc]
  rw [mul_div_cancel₀ _ hnp]
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => tsum_nonneg fun _ => sq_nonneg _)]
  symm
  let f (k : ℕ) (hk : k ∈ range N.val) : ↥(Icc 1 N.val) :=
    ⟨k+1,mem_Icc.mpr ⟨by omega,mem_range.mp hk⟩⟩
  apply sum_bij f
  · exact fun _ _ => mem_univ _
  · intro a ha b hb h
    exact Nat.succ.inj (congrArg Subtype.val h)
  · intro j _
    obtain ⟨h1,h2⟩ := mem_Icc.mp j.property
    refine ⟨j.val-1, mem_range.mpr (by omega), ?_⟩
    apply Subtype.ext
    change j.val-1+1 = j.val
    omega
  · intro k hk
    have hn := mem_range.mp hk
    simp only [hv k hn, f]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (pmf_square_summable _)).symm

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
