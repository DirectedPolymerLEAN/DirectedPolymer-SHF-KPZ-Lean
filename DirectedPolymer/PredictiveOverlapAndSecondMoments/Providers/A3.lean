module

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy
public import DirectedPolymer.L2AndConcentration
public import DirectedPolymer.SharpSecondMoments
public import DirectedPolymer.DisorderPhases
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Data.Finset.Range

public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointOverlap
public import DirectedPolymer.RandomEnvironment.Proofs.Martingale
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
public import DirectedPolymer.RandomEnvironment.DisorderPhaseProofs.PartitionShifts
public import DirectedPolymer.FreeEnergy.Proofs.LogIntegrability
public import DirectedPolymer.FiniteVolume.OverlapProofs.PmfSums
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.Prediction

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal NNReal Topology BigOperators
universe u v
namespace DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments.Providers
public section

theorem predictiveEndpointProbability_normalization_and_overlap_bounds : (
∀ {d : ℕ+}
    (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m < n) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m (n - 1)
      (Nat.le_sub_one_of_lt hmn) x ≠ ∞),
  let π := predictiveEndpointProbability p w m n hmn x hFinite
  HasSum π 1 ∧ (∀ y, 0 ≤ π y ∧ π y ≤ 1) ∧
  Summable (fun y => π y ^ 2) ∧
  0 < predictiveEndpointOverlap p w m n hmn x hFinite ∧
  predictiveEndpointOverlap p w m n hmn x hFinite ≤ 1
) := by
  exact @DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments.predictiveEndpointProbability_normalization_and_overlap_bounds

end
end DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments.Providers
