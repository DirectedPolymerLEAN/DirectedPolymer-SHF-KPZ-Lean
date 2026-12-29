module

public import DirectedPolymer.ReferenceWalk.CollisionProbability

set_option autoImplicit false
set_option linter.unusedVariables false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer
@[expose] public section

/-- Expected total number of collisions at strictly positive times, allowing infinity. -/
noncomputable def referenceWalkCollisionGreenFunction {d : ℕ+}
    (p : PMF (LatticeSite d)) : ℝ≥0∞ :=
  ∑' j : ℕ+, referenceWalkCollisionProbability p (j : ℕ)

end
end DirectedPolymer
