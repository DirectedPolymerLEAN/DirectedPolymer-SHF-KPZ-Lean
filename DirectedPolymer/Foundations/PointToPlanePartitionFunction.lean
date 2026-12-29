module

public import DirectedPolymer.Foundations.PointToPointPartitionFunction

set_option autoImplicit false

open scoped BigOperators Classical ENNReal

namespace DirectedPolymer

@[expose] public section

/-- Partition function from (m,x) to time n with unrestricted endpoint, summed over endpoints. -/
noncomputable def pointToPlanePartitionFunction {d : ℕ+}
    (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d) : ℝ≥0∞ :=
  ∑' y : LatticeSite d, pointToPointPartitionFunction p w m n hmn x y

end
end DirectedPolymer
