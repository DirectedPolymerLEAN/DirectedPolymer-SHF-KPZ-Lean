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
public import DirectedPolymer.OverlapAndDowncrossing.Providers.Support.PairStep
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

open CollisionSecondMoments
open OverlapAndDowncrossing.Proofs

/-- Adapt the one-step path expansion of OverlapAndDowncrossing.PairStep to
count only meetings strictly after the given cutoff. -/
@[expose] noncomputable def lateMeetings {d : ℕ+} (m n : ℕ) (s t : PathIncrements d n) :
    ℝ≥0∞ :=
  ∑ k ∈ Finset.Ico m n,
    if incrementPrefixSum s (k+1) = incrementPrefixSum t (k+1) then 1 else 0

lemma lateMeetings_extend {d : ℕ+} (m n : ℕ) (s t : PathIncrements d n)
    (i j : PathIncrements d 1) :
    lateMeetings m n s t ≤ lateMeetings m (n+1) (Fin.append s i) (Fin.append t j) := by
  unfold lateMeetings
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset
    (Finset.Ico_subset_Ico le_rfl (Nat.le_succ n)))
  apply Finset.sum_congr rfl
  intro k hk
  have he : k+1 ≤ n := (Finset.mem_Ico.mp hk).2
  rw [incrementPrefixSum_append_left s i he, incrementPrefixSum_append_left t j he]

variable {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r}) (x : LatticeSite d)

@[expose] noncomputable def weightedLateMeetings (m n : ℕ) : ℝ≥0∞ :=
  ∑' s : PathIncrements d n, ∑' t : PathIncrements d n,
    incrementPolymerWeight p w 0 x s * incrementPolymerWeight p w 0 x t * lateMeetings m n s t

lemma weightedLateMeetings_step (m n : ℕ) :
    let Y (s : PathIncrements d n) :=
      pointToPlanePartitionFunction p w n (n+1) (Nat.le_succ _) (x + ∑ i, s i)
    (∑' s : PathIncrements d n, ∑' t : PathIncrements d n,
      (incrementPolymerWeight p w 0 x s * incrementPolymerWeight p w 0 x t *
        lateMeetings m n s t) * (Y s * Y t)) ≤ weightedLateMeetings p w x m (n+1) := by
  intro Y
  unfold weightedLateMeetings
  rw [tsum_pair_append n 1]
  refine ENNReal.tsum_le_tsum fun s => ENNReal.tsum_le_tsum fun t => ?_
  simp only [Y,step_mass]
  rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  simp only [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ENNReal.tsum_le_tsum fun j => ?_
  rw [incrementPolymerWeight_append,incrementPolymerWeight_append,zero_add]
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (lateMeetings_extend m n s t i j) _)
  ac_rfl

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
