module

public import DirectedPolymer.FreeEnergyAndL2
public import DirectedPolymer.RandomEnvironment.DisorderFiltration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
@[expose] public section

def ConvexOrder (μ ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
  Integrable (id : ℝ → ℝ) μ ∧ Integrable (id : ℝ → ℝ) ν ∧
  ∀ f : ℝ → ℝ, ConvexOn ℝ Set.univ f → Integrable f μ → Integrable f ν →
    (∫ r, f r ∂μ) ≤ ∫ r, f r ∂ν

end
end DirectedPolymer
