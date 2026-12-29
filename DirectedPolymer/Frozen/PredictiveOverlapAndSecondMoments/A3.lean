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
import DirectedPolymer.PredictiveOverlapAndSecondMoments.Providers.A3

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
@[expose] public section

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
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.PredictiveOverlapAndSecondMoments.Providers.predictiveEndpointProbability_normalization_and_overlap_bounds
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
