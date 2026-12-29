module

public import DirectedPolymer.Foundations.UnnormalizedPolymerWeight

set_option autoImplicit false

open scoped BigOperators Classical ENNReal

namespace DirectedPolymer

@[expose] public section

/-- Partition function from (m,x) to (n,y), using an unconditioned endpoint indicator. -/
noncomputable def pointToPointPartitionFunction {d : ℕ+}
    (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m ≤ n) (x y : LatticeSite d) : ℝ≥0∞ :=
  ∑' a : PathIncrements d (n - m),
    if pathPosition m n x a ⟨n, hmn, le_rfl⟩ = y then
      unnormalizedPolymerWeight p w m n hmn x a else 0

end
end DirectedPolymer
