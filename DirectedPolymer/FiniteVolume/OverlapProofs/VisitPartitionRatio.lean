module

public import DirectedPolymer.FiniteVolume.OverlapProofs.PmfSums
public import DirectedPolymer.FiniteVolume.Identities.Concatenation
import Mathlib.Tactic

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.GibbsOverlap
public section

theorem increment_visit_sum {d : ℕ+}
    (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m A B : ℕ) (x y : LatticeSite d) :
    (∑' c : PathIncrements d (A + B),
      if x + incrementPrefixSum c A = y then incrementPolymerWeight p w m x c else 0) =
      (∑' a : PathIncrements d A,
        if x + ∑ i : Fin A, a i = y then incrementPolymerWeight p w m x a else 0) *
      (∑' b : PathIncrements d B, incrementPolymerWeight p w (m + A) y b) := by
  classical
  rw [tsum_increment_append]
  simp_rw [incrementPrefixSum_append_left _ _ le_rfl, incrementPrefixSum_length,
    incrementPolymerWeight_append]
  rw [← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro a
  by_cases h : x + ∑ i : Fin A, a i = y
  · simp only [h, ite_true]
    rw [ENNReal.tsum_mul_left]
  · simp only [h, ite_false, zero_mul, tsum_zero]

theorem visit_weight_sum {d : ℕ+}
    (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m k N : ℕ) (hmk : m ≤ k) (hkN : k ≤ N) (x y : LatticeSite d) :
    (∑' s : PathIncrements d (N - m),
      if pathPosition m N x s ⟨k, hmk, hkN⟩ = y then
        unnormalizedPolymerWeight p w m N (hmk.trans hkN) x s else 0) =
      pointToPointPartitionFunction p w m k hmk x y *
        pointToPlanePartitionFunction p w k N hkN y := by
  classical
  simp_rw [pathPosition_eq_incrementPrefixSum,
    unnormalizedPolymerWeight_eq_incrementPolymerWeight,
    pointToPointPartitionFunction_eq_increment_sum,
    pointToPlanePartitionFunction_eq_increment_sum]
  have hL : N - m = (k - m) + (N - k) := by omega
  rw [hL]
  have hm : m + (k - m) = k := by omega
  simpa only [hm] using increment_visit_sum p w m (k - m) (N - k) x y

theorem visit_partition_ratio {d : ℕ+}
    (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N hmN x ≠ ∞)
    (k : ℕ) (hmk : m ≤ k) (hkN : k ≤ N) (y : LatticeSite d) :
    polymerVisitProbability p w m N hmN x hFinite ⟨k, hmk, hkN⟩ y =
      ((pointToPointPartitionFunction p w m k hmk x y *
        pointToPlanePartitionFunction p w k N hkN y) /
          pointToPlanePartitionFunction p w m N hmN x).toReal := by
  classical
  unfold polymerVisitProbability
  congr 1
  rw [PMF.map_apply]
  simp only [polymerMeasure, PMF.normalize_apply]
  rw [← pointToPlanePartitionFunction_eq_tsum,
    ← visit_weight_sum p w m k N hmk hkN x y,
    div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro s
  by_cases h : pathPosition m N x s ⟨k, hmk, hkN⟩ = y
  · simp only [h, ite_true]
  · simp only [h, Ne.symm h, ite_false, zero_mul]

end
end DirectedPolymer.Internal.GibbsOverlap
