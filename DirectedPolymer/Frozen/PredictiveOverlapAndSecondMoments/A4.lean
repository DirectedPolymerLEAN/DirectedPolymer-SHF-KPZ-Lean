-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy
public import DirectedPolymer.L2AndConcentration
public import DirectedPolymer.SharpSecondMoments
public import DirectedPolymer.DisorderPhases
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Data.Finset.Range

public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointOverlap
import DirectedPolymer.PredictiveOverlapAndSecondMoments.Providers.A4

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
@[expose] public section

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
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments.Providers.normalizedPointToPlane_ratio_eq_predictive_weighted_mean
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
