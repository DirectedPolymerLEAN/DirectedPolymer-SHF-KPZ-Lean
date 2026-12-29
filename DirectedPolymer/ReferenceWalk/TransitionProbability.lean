module

public import DirectedPolymer.Foundations.ReferencePathProbability
public import DirectedPolymer.Foundations.PathPosition

/-! Reference walk transition probability, without a Gibbs weight. -/

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators Classical ENNReal

namespace DirectedPolymer
@[expose] public section

/-- Reference walk transition probability, without a Gibbs weight. -/
noncomputable def referenceWalkTransitionProbability {d : ℕ+}
    (p : PMF (LatticeSite d)) (m n : ℕ) (hmn : m ≤ n)
    (x y : LatticeSite d) : ℝ≥0∞ :=
  ∑' a : PathIncrements d (n - m),
    if pathPosition m n x a ⟨n, hmn, le_rfl⟩ = y then referencePathProbability p a else 0

end
end DirectedPolymer
