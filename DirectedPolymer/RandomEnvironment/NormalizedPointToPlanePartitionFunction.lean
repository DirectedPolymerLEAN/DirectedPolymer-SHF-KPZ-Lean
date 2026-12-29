module

public import DirectedPolymer.RandomEnvironment.NormalizedPointToPointPartitionFunction

/-! The normalized point-to-plane partition function, summed over endpoints. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal

namespace DirectedPolymer
@[expose] public section

/-- The normalized point-to-plane partition function, summed over endpoints. -/
noncomputable def normalizedPointToPlanePartitionFunction {d : ℕ+}
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (m n : ℕ) (hmn : m ≤ n)
    (x : LatticeSite d) : ℝ≥0∞ :=
  ∑' y : LatticeSite d, normalizedPointToPointPartitionFunction p ν β hExp ω m n hmn x y

end
end DirectedPolymer
