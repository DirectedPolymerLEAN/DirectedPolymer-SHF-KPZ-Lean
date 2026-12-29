module

public import DirectedPolymer
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Basic
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal
@[expose] public section

/-- Sum the increments whose indices precede the specified number of steps. -/
def incrementPrefixSum {d : ℕ+} {L : ℕ} (a : PathIncrements d L) (j : ℕ) :
    LatticeSite d :=
  ∑ i : Fin L, if i.val < j then a i else 0

theorem incrementPrefixSum_length {d : ℕ+} {L : ℕ} (a : PathIncrements d L) :
    incrementPrefixSum a L = ∑ i : Fin L, a i := by
  unfold incrementPrefixSum
  apply Finset.sum_congr rfl
  intro i _
  exact ite_eq_left i.isLt

theorem pathPosition_eq_incrementPrefixSum {d : ℕ+} (m n : ℕ)
    (x : LatticeSite d) (a : PathIncrements d (n - m)) (t : Set.Icc m n) :
    pathPosition m n x a t = x + incrementPrefixSum a (t.val - m) := by
  unfold pathPosition incrementPrefixSum
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have ht := t.property.1
  have h : (m + i.val + 1 ≤ t.val) ↔ i.val < t.val - m := by omega
  simp only [h]

theorem pathPosition_endpoint {d : ℕ+} (m n : ℕ) (hmn : m ≤ n)
    (x : LatticeSite d) (a : PathIncrements d (n - m)) :
    pathPosition m n x a ⟨n, hmn, le_rfl⟩ = x + ∑ i : Fin (n - m), a i := by
  rw [pathPosition_eq_incrementPrefixSum, incrementPrefixSum_length]

theorem incrementPrefixSum_append_left {d : ℕ+} {A B t : ℕ}
    (a : PathIncrements d A) (b : PathIncrements d B) (ht : t ≤ A) :
    incrementPrefixSum (Fin.append a b) t = incrementPrefixSum a t := by
  unfold incrementPrefixSum
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd]
  have hz : (∑ i : Fin B, if A + i.val < t then b i else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right (by omega)
  rw [hz, add_zero]

theorem incrementPrefixSum_append_right {d : ℕ+} {A B : ℕ}
    (a : PathIncrements d A) (b : PathIncrements d B) (t : ℕ) :
    incrementPrefixSum (Fin.append a b) (A + t) =
      (∑ i : Fin A, a i) + incrementPrefixSum b t := by
  unfold incrementPrefixSum
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd,
    Nat.add_lt_add_iff_left]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact ite_eq_left (by omega)

/-- Environmental product written using the number of increments as its horizon. -/
noncomputable def incrementSiteWeight {d : ℕ+} {L : ℕ}
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m : ℕ) (x : LatticeSite d) (a : PathIncrements d L) : ℝ :=
  ∏ j : Fin L,
    (w (⟨m + j.val + 1, Nat.succ_pos _⟩,
      x + incrementPrefixSum a (j.val + 1))).val

theorem pathWeight_val_eq_incrementSiteWeight {d : ℕ+}
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
    (a : PathIncrements d (n - m)) :
    (pathWeight w m n hmn x a).val = incrementSiteWeight w m x a := by
  unfold pathWeight incrementSiteWeight
  dsimp only
  apply Finset.prod_congr rfl
  intro j _
  rw [pathPosition_eq_incrementPrefixSum]
  have hj : m + j.val + 1 - m = j.val + 1 := by omega
  rw [hj]

theorem incrementSiteWeight_pos {d : ℕ+} {L : ℕ}
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m : ℕ) (x : LatticeSite d) (a : PathIncrements d L) :
    0 < incrementSiteWeight w m x a := by
  unfold incrementSiteWeight
  exact Finset.prod_pos (fun i _ => (w _).property)

theorem referencePathProbability_append {d : ℕ+} {A B : ℕ}
    (p : PMF (LatticeSite d)) (a : PathIncrements d A) (b : PathIncrements d B) :
    referencePathProbability p (Fin.append a b) =
      referencePathProbability p a * referencePathProbability p b := by
  unfold referencePathProbability
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem incrementSiteWeight_append {d : ℕ+} {A B : ℕ}
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m : ℕ) (x : LatticeSite d) (a : PathIncrements d A) (b : PathIncrements d B) :
    incrementSiteWeight w m x (Fin.append a b) =
      incrementSiteWeight w m x a *
        incrementSiteWeight w (m + A) (x + ∑ i : Fin A, a i) b := by
  unfold incrementSiteWeight
  rw [Fin.prod_univ_add]
  simp only [Fin.val_castAdd, Fin.val_natAdd]
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    rw [incrementPrefixSum_append_left a b (by omega)]
  · apply Finset.prod_congr rfl
    intro j _
    rw [Nat.add_assoc A j.val 1, incrementPrefixSum_append_right]
    simp only [add_assoc]

/-- The original unnormalized polymer weight, expressed by its increment count. -/
noncomputable def incrementPolymerWeight {d : ℕ+} {L : ℕ}
    (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m : ℕ) (x : LatticeSite d) (a : PathIncrements d L) : ℝ≥0∞ :=
  referencePathProbability p a * ENNReal.ofReal (incrementSiteWeight w m x a)

theorem unnormalizedPolymerWeight_eq_incrementPolymerWeight {d : ℕ+}
    (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d) (a : PathIncrements d (n - m)) :
    unnormalizedPolymerWeight p w m n hmn x a = incrementPolymerWeight p w m x a := by
  unfold unnormalizedPolymerWeight incrementPolymerWeight
  rw [pathWeight_val_eq_incrementSiteWeight]

theorem incrementPolymerWeight_append {d : ℕ+} {A B : ℕ}
    (p : PMF (LatticeSite d)) (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m : ℕ) (x : LatticeSite d) (a : PathIncrements d A) (b : PathIncrements d B) :
    incrementPolymerWeight p w m x (Fin.append a b) =
      incrementPolymerWeight p w m x a *
        incrementPolymerWeight p w (m + A) (x + ∑ i : Fin A, a i) b := by
  unfold incrementPolymerWeight
  rw [referencePathProbability_append, incrementSiteWeight_append,
    ENNReal.ofReal_mul (le_of_lt (incrementSiteWeight_pos w m x a))]
  ac_rfl

end
end DirectedPolymer.Internal
