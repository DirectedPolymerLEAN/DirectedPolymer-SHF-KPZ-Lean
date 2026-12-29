module

public import Mathlib.Probability.Moments.Basic

/-! The positive single-site weight normalized at an admissible parameter. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal

namespace DirectedPolymer
@[expose] public section

/-- The positive single-site weight normalized at an admissible parameter. -/
noncomputable def normalizedDisorderWeight (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) (_hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
    (r : ℝ) : {s : ℝ // 0 < s} :=
  ⟨Real.exp (β * r - cgf id ν β), Real.exp_pos _⟩

end
end DirectedPolymer
