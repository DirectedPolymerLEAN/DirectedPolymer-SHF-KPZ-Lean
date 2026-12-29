module

public import DirectedPolymer.Frozen.RenewalEquations.InequalityComparison
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Data.Finset.Range
import Mathlib.Tactic

/-! Uniform bounds in the time index from renewal and finite block inequalities.
The sequences may have either sign. The forcing bound and the kernel or factor stay fixed. -/

set_option autoImplicit false
open scoped BigOperators
namespace DirectedPolymer.Internal.FractionalMoments
public section

/-- Apply the certified renewal comparison to a constant upper bound. -/
theorem renewal_convolution_uniform_bound : (
∀ (a : ℕ → ℝ) (q : ℕ+ → ℝ) (B : ℝ),
  0 ≤ B → (∀ r, 0 ≤ q r) → Summable q → (∑' r : ℕ+, q r) < 1 →
  (∀ n, a n ≤ B +
    ∑ j : Fin n, q ⟨j.val + 1, Nat.succ_pos j.val⟩ * a (n - (j.val + 1))) →
  ∀ n, a n ≤ B / (1 - ∑' r : ℕ+, q r)
) := by
  intro a q B hB hq hsum hmass ha
  let ρ := ∑' r : ℕ+, q r
  let M := B / (1 - ρ)
  have hden : 0 < 1 - ρ := sub_pos.mpr hmass
  have hM : 0 ≤ M := div_nonneg hB hden.le
  have hfix : B + ρ * M = M := by
    have h := div_mul_cancel₀ B hden.ne'
    change M * (1 - ρ) = B at h
    linarith only [h]
  apply le_of_renewal_convolution_inequalities q hq (fun _ => B) a (fun _ => M) ha
  intro n
  have hinj : Function.Injective (fun j : Fin n => (⟨j.val + 1, Nat.succ_pos j.val⟩ : ℕ+)) := by
    intro i j h
    apply Fin.ext
    have hv : i.val + 1 = j.val + 1 := congrArg (fun k : ℕ+ => k.val) h
    exact Nat.add_right_cancel hv
  have hfinite : (∑ j : Fin n, q ⟨j.val + 1, Nat.succ_pos j.val⟩) ≤ ρ := by
    classical
    let e : Fin n → ℕ+ := fun j => ⟨j.val + 1, Nat.succ_pos j.val⟩
    calc
      (∑ j : Fin n, q (e j)) = ∑ r ∈ Finset.univ.image e, q r := by
        rw [Finset.sum_image]
        intro i _ j _ h
        exact hinj h
      _ ≤ ρ := hsum.sum_le_tsum _ (fun r _ => hq r)

  calc
    B + ∑ j : Fin n, q ⟨j.val + 1, Nat.succ_pos j.val⟩ * M =
        B + (∑ j : Fin n, q ⟨j.val + 1, Nat.succ_pos j.val⟩) * M := by
      rw [Finset.sum_mul]
    _ ≤ B + ρ * M := add_le_add le_rfl (mul_le_mul_of_nonneg_right hfinite hM)
    _ = M := hfix

/-- Strong induction controls the actual maximum over all earlier allowed times. -/
theorem finite_block_uniform_bound : (
∀ (a : ℕ → ℝ) (L : ℕ) (B ρ : ℝ),
  0 < L → 0 ≤ B → 0 ≤ ρ → ρ < 1 →
  (∀ n, n < L → a n ≤ B) →
  (∀ n, L ≤ n →
    a n ≤ B + ρ *
      (Finset.range (n - L + 1)).sup'
        (Finset.nonempty_range_add_one (n := n - L)) a) →
  ∀ n, a n ≤ B / (1 - ρ)
) := by
  intro a L B ρ hL hB hρ hρ1 hbase hrec n
  let M := B / (1 - ρ)
  have hden : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hBM : B ≤ M := (le_div_iff₀ hden).mpr (by nlinarith only [hB, hρ])
  have hfix : B + ρ * M = M := by
    have h := div_mul_cancel₀ B hden.ne'
    change M * (1 - ρ) = B at h
    linarith only [h]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < L
    · exact (hbase n hn).trans hBM
    · have hmax : (Finset.range (n - L + 1)).sup'
          (Finset.nonempty_range_add_one (n := n - L)) a ≤ M := by
        apply Finset.sup'_le
        intro k hk
        have hk' := Finset.mem_range.mp hk
        exact ih k (by omega)
      exact (hrec n (Nat.le_of_not_gt hn)).trans
        ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hmax hρ)).trans_eq hfix)

end
end DirectedPolymer.Internal.FractionalMoments
