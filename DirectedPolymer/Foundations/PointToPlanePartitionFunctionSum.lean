module

public import DirectedPolymer.Foundations.PointToPlanePartitionFunction

set_option autoImplicit false

open scoped BigOperators Classical ENNReal

namespace DirectedPolymer

public section

/-- Summing over endpoints equals summing each path contribution once. -/
theorem pointToPlanePartitionFunction_eq_tsum {d : ℕ+}
    (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d) :
    pointToPlanePartitionFunction p w m n hmn x =
      ∑' a : PathIncrements d (n - m), unnormalizedPolymerWeight p w m n hmn x a := by
  classical
  unfold pointToPlanePartitionFunction pointToPointPartitionFunction
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro a
  simp

end
end DirectedPolymer
