module

public import DirectedPolymer.FreeEnergyAndL2
public import DirectedPolymer.RandomEnvironment.DisorderFiltration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

public import DirectedPolymer.PolymerComparisons.ConvexOrder

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
@[expose] public section

noncomputable def normalizedPointToPlanePartitionFunctionLaw {d : ℕ+}
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (n : ℕ) : Measure ℝ :=
  (Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)).map
    (fun η => (normalizedPointToPlanePartitionFunction p ν β hExp η 0 n (Nat.zero_le n) 0).toReal)

end
end DirectedPolymer
