-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.RandomEnvironment.EnvironmentShift
public import DirectedPolymer.RandomEnvironment.WeakDisorder
public import DirectedPolymer.RandomEnvironment.StrongDisorder
public import DirectedPolymer.MartingaleLimits
import DirectedPolymer.RandomEnvironment.DisorderPhaseProviders.NormalizedPartitionFunctionsEnvironmentShift

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer
public section

theorem normalizedPartitionFunctions_environmentShift : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun s : ℝ => Real.exp (β * s)) ν)
  (ω : ℕ+ × LatticeSite d → ℝ) (r : ℕ) (z : LatticeSite d)
  (m n : ℕ) (hmn : m ≤ n) (x y : LatticeSite d),
  (normalizedPointToPointPartitionFunction p ν β hExp (environmentShift r z ω) m n hmn x y =
    normalizedPointToPointPartitionFunction p ν β hExp ω (r + m) (r + n)
      (Nat.add_le_add_left hmn r) (z + x) (z + y)) ∧
  (normalizedPointToPlanePartitionFunction p ν β hExp (environmentShift r z ω) m n hmn x =
    normalizedPointToPlanePartitionFunction p ν β hExp ω (r + m) (r + n)
      (Nat.add_le_add_left hmn r) (z + x))
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.DisorderPhases.normalizedPartitionFunctions_environmentShift
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
