/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Internal.ConditionalMean.CumulativeScalars.
Original source fingerprint: c55140905f3b2d46b6d4fdeeb7f4a3d6b7ac40dfeabcb54271133c1595a3d90e.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Finite reciprocal-square-root sums for the cumulative renewal estimate. -/

open scoped BigOperators
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ConditionalMean
public section

/-- Each reciprocal-square-root term is bounded by a telescoping increment. -/
theorem inv_sqrt_succ_le_sqrt_increment (n : ℕ) :
    (Real.sqrt ((n : ℝ) + 1))⁻¹ ≤
      2 * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ)) := by
  let A := Real.sqrt ((n : ℝ) + 1)
  let B := Real.sqrt (n : ℝ)
  have hA : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hBA : B ≤ A := Real.sqrt_le_sqrt (by linarith only [Nat.cast_nonneg (α := ℝ) n])
  have hD : 0 ≤ A - B := sub_nonneg.mpr hBA
  have hprod : (A - B) * (A + B) = 1 := by
    have hA2 := Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity)
    have hB2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
    dsimp only [A, B]
    nlinarith only [hA2, hB2]
  have hsum : A + B ≤ 2 * A := by linarith only [hBA]
  change A⁻¹ ≤ 2 * (A - B)
  rw [← one_div]
  apply (div_le_iff₀ hA).mpr
  calc
    1 = (A - B) * (A + B) := hprod.symm
    _ ≤ (A - B) * (2 * A) := mul_le_mul_of_nonneg_left hsum hD
    _ = (2 * (A - B)) * A := by ring

/-- The bound includes the empty partial sum and has a fixed numerical constant. -/
theorem sum_inv_sqrt_succ_le (N : ℕ) :
    (∑ n ∈ Finset.range N, (Real.sqrt ((n : ℝ) + 1))⁻¹) ≤
      2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, Real.sqrt_zero,
      mul_zero, le_refl]
  | succ N ih =>
    calc
      (∑ n ∈ Finset.range (N + 1), (Real.sqrt ((n : ℝ) + 1))⁻¹) =
          (∑ n ∈ Finset.range N, (Real.sqrt ((n : ℝ) + 1))⁻¹) +
            (Real.sqrt ((N : ℝ) + 1))⁻¹ := Finset.sum_range_succ _ _
      _ ≤ 2 * Real.sqrt (N : ℝ) +
          2 * (Real.sqrt ((N : ℝ) + 1) - Real.sqrt (N : ℝ)) :=
        add_le_add ih (inv_sqrt_succ_le_sqrt_increment N)
      _ = 2 * Real.sqrt ((N + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]
        ring

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ConditionalMean
