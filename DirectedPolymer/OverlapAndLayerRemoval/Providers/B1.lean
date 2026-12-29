module
public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.B1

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
namespace DirectedPolymer.Internal.OverlapAndLayerRemoval.Providers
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
  @DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs.partitionFunction_ratio_and_polymerVisitProbability_restore_time_layer

end
end DirectedPolymer.Internal.OverlapAndLayerRemoval.Providers
