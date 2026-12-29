module

public import DirectedPolymer.RandomEnvironment.DisorderPhaseProofs.PartitionShifts

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.DisorderPhases
public section

theorem partitionFunctions_environmentShift : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (β : ℝ)
  (ω : ℕ+ × LatticeSite d → ℝ) (r : ℕ) (z : LatticeSite d)
  (m n : ℕ) (hmn : m ≤ n) (x y : LatticeSite d),
  (pointToPointPartitionFunction p (gibbsFactor β (environmentShift r z ω)) m n hmn x y =
    pointToPointPartitionFunction p (gibbsFactor β ω) (r + m) (r + n)
      (Nat.add_le_add_left hmn r) (z + x) (z + y)) ∧
  (pointToPlanePartitionFunction p (gibbsFactor β (environmentShift r z ω)) m n hmn x =
    pointToPlanePartitionFunction p (gibbsFactor β ω) (r + m) (r + n)
      (Nat.add_le_add_left hmn r) (z + x))
) := by
  exact partitionFunctions_environmentShift_proof

end
end DirectedPolymer.Internal.DisorderPhases
