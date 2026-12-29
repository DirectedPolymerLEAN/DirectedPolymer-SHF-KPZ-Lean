module

public import DirectedPolymer.FiniteVolume.Identities.PathSplitting

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal
public section

theorem pointToPointPartitionFunction_eq_increment_sum {d : ℕ+}
    (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m ≤ n) (x y : LatticeSite d) :
    pointToPointPartitionFunction p w m n hmn x y =
      ∑' a : PathIncrements d (n - m),
        if x + ∑ i : Fin (n - m), a i = y then incrementPolymerWeight p w m x a else 0 := by
  unfold pointToPointPartitionFunction
  apply tsum_congr
  intro a
  rw [pathPosition_endpoint m n hmn, unnormalizedPolymerWeight_eq_incrementPolymerWeight]

theorem pointToPlanePartitionFunction_eq_increment_sum {d : ℕ+}
    (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d) :
    pointToPlanePartitionFunction p w m n hmn x =
      ∑' a : PathIncrements d (n - m), incrementPolymerWeight p w m x a := by
  rw [pointToPlanePartitionFunction_eq_tsum]
  apply tsum_congr
  intro a
  exact unnormalizedPolymerWeight_eq_incrementPolymerWeight p w m n hmn x a

/-- Reindex a nonnegative path sum by its prefix and suffix, without a finiteness assumption. -/
theorem tsum_increment_append {d : ℕ+} (A B : ℕ)
    (f : PathIncrements d (A + B) → ℝ≥0∞) :
    (∑' c, f c) = ∑' a : PathIncrements d A, ∑' b : PathIncrements d B,
      f (Fin.append a b) := by
  rw [← (Fin.appendEquiv A B).tsum_eq f, ENNReal.tsum_prod']
  rfl

/-- Group nonnegative weights by a specified endpoint. -/
theorem tsum_group_endpoint {α β : Type*} [DecidableEq β] (u : α → ℝ≥0∞)
    (g : α → β) (F : β → ℝ≥0∞) :
    (∑' a, u a * F (g a)) =
      ∑' z, (∑' a, if g a = z then u a else 0) * F z := by
  symm
  simp_rw [← ENNReal.tsum_mul_right, ite_mul, zero_mul]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro a
  rw [tsum_eq_single (g a)]
  · simp only [ite_true]
  · intro z hz
    simp only [Ne.symm hz, ite_false]

theorem incrementEndpoint_append {d : ℕ+} {A B : ℕ}
    (x : LatticeSite d) (a : PathIncrements d A) (b : PathIncrements d B) :
    x + ∑ i : Fin (A + B), Fin.append a b i =
      (x + ∑ i : Fin A, a i) + ∑ i : Fin B, b i := by
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, add_assoc]

theorem increment_pointToPoint_concatenation {d : ℕ+}
    (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m A B : ℕ) (x y : LatticeSite d) :
    (∑' c : PathIncrements d (A + B),
      if x + ∑ i : Fin (A + B), c i = y then incrementPolymerWeight p w m x c else 0) =
    ∑' z : LatticeSite d,
      (∑' a : PathIncrements d A,
        if x + ∑ i : Fin A, a i = z then incrementPolymerWeight p w m x a else 0) *
      (∑' b : PathIncrements d B,
        if z + ∑ i : Fin B, b i = y then incrementPolymerWeight p w (m + A) z b else 0) := by
  classical
  rw [tsum_increment_append]
  simp_rw [incrementEndpoint_append, incrementPolymerWeight_append]
  calc
    _ = ∑' a : PathIncrements d A, incrementPolymerWeight p w m x a *
        (∑' b : PathIncrements d B,
          if (x + ∑ i : Fin A, a i) + ∑ i : Fin B, b i = y then
            incrementPolymerWeight p w (m + A) (x + ∑ i : Fin A, a i) b else 0) := by
      apply tsum_congr
      intro a
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro b
      split_ifs <;> simp only [mul_zero]
    _ = _ := tsum_group_endpoint
      (fun a : PathIncrements d A => incrementPolymerWeight p w m x a)
      (fun a : PathIncrements d A => x + ∑ i : Fin A, a i)
      (fun z => ∑' b : PathIncrements d B,
        if z + ∑ i : Fin B, b i = y then incrementPolymerWeight p w (m + A) z b else 0)

theorem increment_pointToPlane_concatenation {d : ℕ+}
    (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m A B : ℕ) (x : LatticeSite d) :
    (∑' c : PathIncrements d (A + B), incrementPolymerWeight p w m x c) =
    ∑' z : LatticeSite d,
      (∑' a : PathIncrements d A,
        if x + ∑ i : Fin A, a i = z then incrementPolymerWeight p w m x a else 0) *
      (∑' b : PathIncrements d B, incrementPolymerWeight p w (m + A) z b) := by
  classical
  rw [tsum_increment_append]
  simp_rw [incrementPolymerWeight_append, ENNReal.tsum_mul_left]
  exact tsum_group_endpoint
    (fun a : PathIncrements d A => incrementPolymerWeight p w m x a)
    (fun a : PathIncrements d A => x + ∑ i : Fin A, a i)
    (fun z => ∑' b : PathIncrements d B, incrementPolymerWeight p w (m + A) z b)

theorem concatenate_pointToPoint {d : ℕ+}
    (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m k n : ℕ) (hmk : m ≤ k) (hkn : k ≤ n) (x y : LatticeSite d) :
    pointToPointPartitionFunction p w m n (hmk.trans hkn) x y =
      ∑' z : LatticeSite d,
        pointToPointPartitionFunction p w m k hmk x z *
          pointToPointPartitionFunction p w k n hkn z y := by
  simp_rw [pointToPointPartitionFunction_eq_increment_sum]
  have hL : n - m = (k - m) + (n - k) := by omega
  rw [hL]
  have hm : m + (k - m) = k := by omega
  simpa only [hm] using
    increment_pointToPoint_concatenation p w m (k - m) (n - k) x y

theorem concatenate_pointToPlane {d : ℕ+}
    (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m k n : ℕ) (hmk : m ≤ k) (hkn : k ≤ n) (x : LatticeSite d) :
    pointToPlanePartitionFunction p w m n (hmk.trans hkn) x =
      ∑' z : LatticeSite d,
        pointToPointPartitionFunction p w m k hmk x z *
          pointToPlanePartitionFunction p w k n hkn z := by
  simp_rw [pointToPlanePartitionFunction_eq_increment_sum,
    pointToPointPartitionFunction_eq_increment_sum]
  have hL : n - m = (k - m) + (n - k) := by omega
  rw [hL]
  have hm : m + (k - m) = k := by omega
  simpa only [hm] using
    increment_pointToPlane_concatenation p w m (k - m) (n - k) x

end
end DirectedPolymer.Internal
