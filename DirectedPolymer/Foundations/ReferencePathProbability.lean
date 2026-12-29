module

public import DirectedPolymer.Foundations.PathIncrements
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Data.Fintype.Fin

set_option autoImplicit false

open scoped BigOperators Classical ENNReal

namespace DirectedPolymer

@[expose] public section

/-- Reference probability of a finite increment sequence for iid increments with law p. -/
noncomputable def referencePathProbability {d : ℕ+} {ℓ : ℕ}
    (p : PMF (LatticeSite d)) (a : PathIncrements d ℓ) : ℝ≥0∞ :=
  ∏ j : Fin ℓ, p (a j)

end
end DirectedPolymer
