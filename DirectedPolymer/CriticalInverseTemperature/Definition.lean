module

public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.EndpointOverlapAndWeakDisorder
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.IntegrableExpMul

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section

noncomputable def criticalInverseTemperature {d : ℕ+}
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] : ℝ≥0∞ :=
  sSup {b : ℝ≥0∞ | ∃ (β : ℝ≥0)
    (hExp : Integrable (fun r : ℝ => Real.exp ((β : ℝ) * r)) ν),
    b = (β : ℝ≥0∞) ∧ WeakDisorder p ν β hExp
      (Measure.infinitePi (fun _ : ℕ+ × LatticeSite d => ν)) (fun j ζ => ζ j) 0}

end
end DirectedPolymer
