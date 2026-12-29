/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Internal.ConstrainedSummability.Criterion.
Original source fingerprint: fe6f06d1296d908a3c4ca606e2953653410b0cab1071c47f3648a348a6ffa696.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.DefectiveConvolution
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Summability from the constrained straddling recurrence

This ordinary conditional lemma converts the window recurrence to the existing
finite-partial-sum convolution criterion. Its actual walk recurrence and kernel
mass bound must be supplied separately; it does not prove the manuscript root.
-/

open scoped BigOperators
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ConstrainedSummability
public section

/-- A nonnegative sequence satisfying a straddling-window inequality with a
summable kernel of mass below one is summable. -/
theorem summable_of_window_recurrence (a q : ℕ → ℝ) (L : ℕ+)
    (ha : ∀ n, 0 ≤ a n) (hq : ∀ n, 0 ≤ q n)
    (hq_sum : Summable q) (hq_mass : (∑' n, q n) < 1)
    (hrec : ∀ n, (L : ℕ) ≤ n →
      a n ≤ ∑ j ∈ Finset.range (n - (L : ℕ) + 1), q (n - j) * a j) :
    Summable a := by
  let b : ℕ → ℝ := fun n => if n < (L : ℕ) then a n else 0
  have hb : ∀ n, 0 ≤ b n := by
    intro n
    exact ite_nonneg (ha n) le_rfl
  have hb_sum : Summable b := by
    apply summable_of_ne_finset_zero (s := Finset.range (L : ℕ))
    intro n hn
    change (if n < (L : ℕ) then a n else 0) = 0
    exact ite_eq_right (by simpa only [Finset.mem_range] using hn)
  apply (summable_of_defective_convolution a b q ha hb hq hb_sum hq_sum hq_mass ?_).1
  intro n
  have hc : 0 ≤ ∑ i ∈ Finset.range (n + 1), q i * a (n - i) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hq i) (ha (n - i)))
  by_cases hn : n < (L : ℕ)
  · change a n ≤ (if n < (L : ℕ) then a n else 0) + _
    rw [ite_eq_left hn]
    exact le_add_of_nonneg_right hc
  · change a n ≤ (if n < (L : ℕ) then a n else 0) + _
    rw [ite_eq_right hn, zero_add]
    have hr := hrec n (Nat.le_of_not_gt hn)
    calc
      a n ≤ ∑ j ∈ Finset.range (n - (L : ℕ) + 1), q (n - j) * a j := hr
      _ ≤ ∑ j ∈ Finset.range (n + 1), q (n - j) * a j :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.succ_le_succ (Nat.sub_le n (L : ℕ))))
          (fun j _ _ => mul_nonneg (hq (n - j)) (ha j))
      _ = ∑ i ∈ Finset.range (n + 1), q i * a (n - i) := by
        rw [← Finset.sum_range_reflect (fun i => q i * a (n - i)) (n + 1)]
        apply Finset.sum_congr rfl
        intro j hj
        have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        simp only [Nat.add_sub_cancel, Nat.sub_sub_self hjn]

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ConstrainedSummability
