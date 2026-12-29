module

public import DirectedPolymer

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal
public section

theorem gibbs_endpoint_probability {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x y : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N hmN x ≠ ∞) :
    (PMF.map
      (fun a : PathIncrements d (N - m) => pathPosition m N x a ⟨N, hmN, le_rfl⟩)
      (polymerMeasure p w m N hmN x hFinite)) y =
      pointToPointPartitionFunction p w m N hmN x y /
        pointToPlanePartitionFunction p w m N hmN x := by
  rw [PMF.map_apply]
  simp only [polymerMeasure, PMF.normalize_apply]
  rw [← pointToPlanePartitionFunction_eq_tsum]
  unfold pointToPointPartitionFunction
  rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro a
  by_cases h : pathPosition m N x a ⟨N, hmN, le_rfl⟩ = y
  · simp only [h, ite_true]
  · simp only [h, Ne.symm h, ite_false, zero_mul]

end
end DirectedPolymer.Internal
