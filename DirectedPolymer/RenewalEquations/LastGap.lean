module

public import DirectedPolymer.BasicRenewalEstimates.MassFunctionBound
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! The last-gap equation follows from the first-gap equation by induction on
interval duration and an interchange of two finite triangular sums. No sign or
normalization assumption is used. The private zero extensions below are only
auxiliary functions for this finite-sum argument; the approved mass function's
ordered-endpoint carrier and literal definition remain unchanged. -/

open scoped BigOperators
namespace DirectedPolymer.Internal.RenewalEquations
public section

theorem last_gap_of_first_gap (u w : ℕ → ℕ → ℝ)
    (hself : ∀ m, u m m = 1)
    (hfirst : ∀ m n, m < n →
      u m n = ∑ i ∈ Finset.Ico (m+1) (n+1), w m i * u i n) :
    ∀ m n, m < n → u m n = ∑ i ∈ Finset.Ico m n, u m i * w i n := by
  have step : ∀ D : ℕ, ∀ m n : ℕ, n-m = D → m < n →
      u m n = ∑ i ∈ Finset.Ico m n, u m i * w i n := by
    intro D
    induction D using Nat.strong_induction_on with
    | h D ih =>
      intro m n hD hmn
      have ht : (∑ j ∈ Finset.Ico (m+1) n, w m j * u j n) =
          ∑ i ∈ Finset.Ico (m+1) n, u m i * w i n := by
        calc
          _ = ∑ j ∈ Finset.Ico (m+1) n,
              ∑ i ∈ Finset.Ico j n, (w m j * u j i) * w i n := by
            apply Finset.sum_congr rfl
            intro j hj
            have hjm := (Finset.mem_Ico.mp hj).1
            have hjn := (Finset.mem_Ico.mp hj).2
            rw [ih (n-j) (by omega) j n rfl hjn, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            exact (mul_assoc _ _ _).symm
          _ = ∑ i ∈ Finset.Ico (m+1) n,
              ∑ j ∈ Finset.Ico (m+1) (i+1), (w m j * u j i) * w i n :=
            Finset.sum_Ico_Ico_comm (m+1) n (fun j i => (w m j * u j i) * w i n)
          _ = _ := by
            apply Finset.sum_congr rfl
            intro i hi
            have hmi : m < i := by have := (Finset.mem_Ico.mp hi).1; omega
            rw [← Finset.sum_mul, ← hfirst m i hmi]
      calc
        u m n = (∑ j ∈ Finset.Ico (m+1) n, w m j * u j n) + w m n := by
          rw [hfirst m n hmn, Finset.sum_Ico_succ_top (by omega)]
          rw [hself n, mul_one]
        _ = w m n + ∑ i ∈ Finset.Ico (m+1) n, u m i * w i n := by rw [ht, add_comm]
        _ = u m m * w m n + ∑ i ∈ Finset.Ico (m+1) n, u m i * w i n := by rw [hself m, one_mul]
        _ = _ := (Finset.sum_eq_sum_Ico_succ_bot hmn (fun i => u m i * w i n)).symm
  intro m n hmn
  exact step (n-m) m n rfl hmn

private noncomputable def intervalMass (K : ℕ → ℕ+ → ℝ) (m n : ℕ) : ℝ :=
  if h : m ≤ n then renewalMassFunction K m n h else 0

private def edgeWeight (K : ℕ → ℕ+ → ℝ) (m n : ℕ) : ℝ :=
  if h : m < n then K m ⟨n-m, Nat.sub_pos_of_lt h⟩ else 0

private theorem intervalMass_eq (K : ℕ → ℕ+ → ℝ) (m n : ℕ) (h : m ≤ n) :
    intervalMass K m n = renewalMassFunction K m n h := dite_eq_left h

private theorem edgeWeight_step (K : ℕ → ℕ+ → ℝ) (m r : ℕ) (hr : 0 < r) :
    edgeWeight K m (m+r) = K m ⟨r,hr⟩ := by
  simp only [edgeWeight, dite_eq_left (Nat.lt_add_of_pos_right hr), Nat.add_sub_cancel_left]

private theorem fin_sum_Ico (f : ℕ → ℝ) (a b : ℕ) :
    (∑ j : Fin (b-a), f (a+j.val)) = ∑ i ∈ Finset.Ico a b, f i := by
  rw [Finset.sum_Ico_eq_sum_range]
  exact Fin.sum_univ_eq_sum_range (fun j => f (a+j)) (b-a)

private theorem intervalMass_first (K : ℕ → ℕ+ → ℝ) (m n : ℕ) (hlt : m < n) :
    intervalMass K m n =
      ∑ i ∈ Finset.Ico (m+1) (n+1), edgeWeight K m i * intervalMass K i n := by
  rw [intervalMass_eq K m n hlt.le,
    DirectedPolymer.Internal.BasicRenewal.mass_firstgap K m n hlt.le hlt]
  calc
    _ = ∑ j : Fin (n-m), edgeWeight K m (m+1+j.val) * intervalMass K (m+1+j.val) n := by
      apply Finset.sum_congr rfl
      intro j _
      have he : m+1+j.val = m+(j.val+1) := by omega
      rw [he, edgeWeight_step K m (j.val+1) (Nat.succ_pos _),
        intervalMass_eq K (m+(j.val+1)) n (by have := j.isLt; omega)]
    _ = _ := by
      rw [← fin_sum_Ico]
      rw [show n+1-(m+1)=n-m from by omega]

theorem mass_last_gap (K : ℕ → ℕ+ → ℝ) (m n : ℕ) (hmn : m ≤ n) (hlt : m < n) :
    renewalMassFunction K m n hmn =
      ∑ j : Fin (n-m), renewalMassFunction K m (m+j.val) (by omega) *
        K (m+j.val) ⟨n-(m+j.val), by have := j.isLt; omega⟩ := by
  have hs : ∀ i, intervalMass K i i = 1 := by
    intro i
    rw [intervalMass_eq K i i (Nat.le_refl i), DirectedPolymer.Internal.BasicRenewal.mass_self]
  have h := last_gap_of_first_gap (intervalMass K) (edgeWeight K) hs (intervalMass_first K) m n hlt
  rw [intervalMass_eq K m n hmn] at h
  rw [h, ← fin_sum_Ico]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalMass_eq K m (m+j.val) (by omega), edgeWeight,
    dite_eq_left (by have := j.isLt; omega)]

end
end DirectedPolymer.Internal.RenewalEquations
