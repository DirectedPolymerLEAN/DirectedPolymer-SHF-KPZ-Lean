module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Annealed free energy, with the infinite case retained. -/

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators Classical ENNReal

namespace DirectedPolymer
@[expose] public section

/-- Annealed free energy, with the infinite case retained. -/
noncomputable def annealedFreeEnergy (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β : ℝ) : EReal :=
  ENNReal.log (∫⁻ r, ENNReal.ofReal (Real.exp (β * r)) ∂ν)

end
end DirectedPolymer
