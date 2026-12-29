module

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy
public import DirectedPolymer.L2AndConcentration
public import DirectedPolymer.SharpSecondMoments
public import DirectedPolymer.DisorderPhases
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Data.Finset.Range

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
@[expose] public section

noncomputable def predictiveEndpointProbability {d : ℕ+}
    (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m < n) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m (n - 1)
      (Nat.le_sub_one_of_lt hmn) x ≠ ∞) (y : LatticeSite d) : ℝ :=
  ∑' z : LatticeSite d, polymerVisitProbability p w m (n - 1)
    (Nat.le_sub_one_of_lt hmn) x hFinite
    ⟨n - 1, Nat.le_sub_one_of_lt hmn, le_rfl⟩ z * (p (y - z)).toReal

end
end DirectedPolymer
