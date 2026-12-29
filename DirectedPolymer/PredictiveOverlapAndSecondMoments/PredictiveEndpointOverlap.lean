module

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy
public import DirectedPolymer.L2AndConcentration
public import DirectedPolymer.SharpSecondMoments
public import DirectedPolymer.DisorderPhases
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Data.Finset.Range

public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointProbability
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
@[expose] public section

noncomputable def predictiveEndpointOverlap {d : ℕ+}
    (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m < n) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m (n - 1)
      (Nat.le_sub_one_of_lt hmn) x ≠ ∞) : ℝ :=
  ∑' y : LatticeSite d, (predictiveEndpointProbability p w m n hmn x hFinite y) ^ 2

end
end DirectedPolymer
