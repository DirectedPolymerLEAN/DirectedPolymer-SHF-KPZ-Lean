module

public import DirectedPolymer.Foundations.ReferencePathProbability
public import DirectedPolymer.Foundations.PathPosition
public import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
set_option linter.unusedVariables false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer
@[expose] public section

/-- Probability that two independent reference walks from the origin meet at time n. -/
noncomputable def referenceWalkCollisionProbability {d : ℕ+}
    (p : PMF (LatticeSite d)) (n : ℕ) : ℝ≥0∞ :=
  ∑' a : PathIncrements d n, ∑' b : PathIncrements d n,
    referencePathProbability p a * referencePathProbability p b *
      (if pathPosition 0 n 0 a ⟨n, Nat.zero_le n, le_rfl⟩ =
          pathPosition 0 n 0 b ⟨n, Nat.zero_le n, le_rfl⟩ then 1 else 0)

end
end DirectedPolymer
