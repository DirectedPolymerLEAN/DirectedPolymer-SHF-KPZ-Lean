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
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.Ratio

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal NNReal Topology BigOperators
universe u v
namespace DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments.Providers
public section

theorem normalizedPointToPlane_ratio_eq_predictive_weighted_mean : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (ω : ℕ+ × LatticeSite d → ℝ) (m n : ℕ) (hmn : m < n) (x : LatticeSite d)
  (hPrev : pointToPlanePartitionFunction p (gibbsFactor β ω) m (n - 1)
    (Nat.le_sub_one_of_lt hmn) x ≠ ∞)
  (hNext : pointToPlanePartitionFunction p (gibbsFactor β ω) m n hmn.le x ≠ ∞),
  let π := predictiveEndpointProbability p (gibbsFactor β ω) m n hmn x hPrev
  let W := normalizedPointToPlanePartitionFunction p ν β hExp ω
  HasSum (fun y => π y * (normalizedDisorderWeight ν β hExp
    (ω (⟨n, Nat.zero_lt_of_lt hmn⟩, y))).val)
    ((W m n hmn.le x).toReal /
      (W m (n - 1) (Nat.le_sub_one_of_lt hmn) x).toReal)
) := by
  exact @DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments.normalizedPointToPlane_ratio_eq_predictive_weighted_mean

end
end DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments.Providers
