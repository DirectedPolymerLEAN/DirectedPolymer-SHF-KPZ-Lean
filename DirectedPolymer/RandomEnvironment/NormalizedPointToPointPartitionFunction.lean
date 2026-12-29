module

public import DirectedPolymer.Foundations.PointToPointPartitionFunction
public import DirectedPolymer.Foundations.GibbsFactor
public import Mathlib.Probability.Moments.Basic

/-! The normalized point-to-point partition function on the actual interval m,n. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal

namespace DirectedPolymer
@[expose] public section

/-- The normalized point-to-point partition function on the actual interval m,n. -/
noncomputable def normalizedPointToPointPartitionFunction {d : ℕ+}
    (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (_hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (m n : ℕ) (hmn : m ≤ n)
    (x y : LatticeSite d) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-((n - m : ℕ) : ℝ) * cgf id ν β)) *
    pointToPointPartitionFunction p (gibbsFactor β ω) m n hmn x y

end
end DirectedPolymer
