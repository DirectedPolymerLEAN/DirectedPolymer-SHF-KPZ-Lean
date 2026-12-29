-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointOverlap
public import Mathlib.Probability.Distributions.Gaussian.Real

public import DirectedPolymer.OverlapAndLayerRemoval.WeightWithoutTimeLayer
import DirectedPolymer.OverlapAndLayerRemoval.Providers.B1

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
@[expose] public section

theorem partitionFunction_ratio_and_polymerVisitProbability_restore_time_layer : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
  (m n : ℕ) (x : LatticeSite d) (k : ℕ+) (hmk : m < (k : ℕ)) (hkn : (k : ℕ) ≤ n)
  (hBefore : pointToPlanePartitionFunction p (weightWithoutTimeLayer w k)
    m n (hmk.le.trans hkn) x ≠ ∞)
  (hAfter : pointToPlanePartitionFunction p w m n (hmk.le.trans hkn) x ≠ ∞),
  let hmn := hmk.le.trans hkn
  let t : Set.Icc m n := ⟨(k : ℕ), hmk.le, hkn⟩
  let w' := weightWithoutTimeLayer w k
  let π := polymerVisitProbability p w' m n hmn x hBefore t
  let a := fun y => π y * (w (k, y)).val
  let Z := ∑' y, a y
  HasSum a ((pointToPlanePartitionFunction p w m n hmn x).toReal /
    (pointToPlanePartitionFunction p w' m n hmn x).toReal) ∧
  0 < Z ∧ ∀ y, polymerVisitProbability p w m n hmn x hAfter t y = a y / Z
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.OverlapAndLayerRemoval.Providers.partitionFunction_ratio_and_polymerVisitProbability_restore_time_layer
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
