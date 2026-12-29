module

public import DirectedPolymer.RandomEnvironment.NormalizedPointToPlanePartitionFunction
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace DirectedPolymer
@[expose] public section

noncomputable def normalizedPointToPlanePartitionFunctionLowerLimit {d : ℕ+}
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (x : LatticeSite d) : ℝ≥0∞ :=
  Filter.liminf (fun n : ℕ =>
    normalizedPointToPlanePartitionFunction p ν β hExp ω 0 n (Nat.zero_le n) x)
    Filter.atTop

end
end DirectedPolymer
