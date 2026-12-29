module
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

/-- The time average over the singleton [k,k] consists of one visit overlap. -/
theorem singleton_interval_overlap_eq {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
    (hf : pointToPlanePartitionFunction p w m n hmn x ≠ ∞)
    (k : ℕ) (hmk : m ≤ k) (hkn : k ≤ n) :
    expectedIntervalOverlap p w m n hmn x hf k k hmk le_rfl hkn =
      ∑' y, (polymerVisitProbability p w m n hmn x hf ⟨k, hmk, hkn⟩ y) ^ 2 := by
  let i : ↥(Finset.Icc k k) := ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩
  unfold expectedIntervalOverlap
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Nat.card_Icc, Nat.add_sub_cancel_left, Nat.cast_one, div_one]
  · intro j _ hne
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp j.property
    exact (hne (Subtype.ext (le_antisymm h₂ h₁))).elim

end
end DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs
