module

public import DirectedPolymer.FreeEnergyAndL2
public import DirectedPolymer.RandomEnvironment.DisorderFiltration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

public import DirectedPolymer.PolymerComparisons.ConvexOrder
public import DirectedPolymer.PolymerComparisons.NormalizedPointToPlanePartitionFunctionLaw

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
@[expose] public section

noncomputable def partitionFunctionIntegrabilityExponent {d : ℕ+}
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν) : ℝ≥0∞ :=
  sSup {b : ℝ≥0∞ | ∃ r : ℝ, 1 ≤ r ∧ b = ENNReal.ofReal r ∧
    (⨆ N : ℕ, ∫⁻ w, (ENNReal.ofReal w) ^ r ∂normalizedPointToPlanePartitionFunctionLaw p ν β hExp N) < ∞}

end
end DirectedPolymer
