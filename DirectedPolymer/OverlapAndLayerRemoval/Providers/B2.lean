module
public import DirectedPolymer.OverlapAndLayerRemoval.Proofs.B2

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


theorem polymerVisitProbability_without_terminal_layer_eq_predictiveEndpointProbability : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
  (m n : ℕ) (hmn : m < n) (x : LatticeSite d)
  (hPrev : pointToPlanePartitionFunction p w m (n - 1)
    (Nat.le_sub_one_of_lt hmn) x ≠ ∞),
  let w' := weightWithoutTimeLayer w ⟨n, Nat.zero_lt_of_lt hmn⟩
  pointToPlanePartitionFunction p w' m n hmn.le x =
    pointToPlanePartitionFunction p w m (n - 1) (Nat.le_sub_one_of_lt hmn) x ∧
  ∃ hf : pointToPlanePartitionFunction p w' m n hmn.le x ≠ ∞,
    ∀ y, polymerVisitProbability p w' m n hmn.le x hf ⟨n, hmn.le, le_rfl⟩ y =
      predictiveEndpointProbability p w m n hmn x hPrev y
) :=
  @DirectedPolymer.Internal.OverlapAndLayerRemoval.Proofs.polymerVisitProbability_without_terminal_layer_eq_predictiveEndpointProbability

end
end DirectedPolymer.Internal.OverlapAndLayerRemoval.Providers
