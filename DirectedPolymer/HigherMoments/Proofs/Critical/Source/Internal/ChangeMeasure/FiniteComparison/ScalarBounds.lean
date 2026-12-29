/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Internal.ChangeMeasure.FiniteComparison.ScalarBounds.
Original source fingerprint: 8289015d83f3c9f86328add0b2a3b2f746d164087c52597b7d0e876cca9a0972.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Elementary power comparisons for the generic finite short-span argument.
No renewal process or actual walk law is an input to these inequalities. -/

namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ChangeMeasure.FiniteComparison
public section

theorem rpow_three_halves_eq (x : ℝ) (hx : 0 < x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  have he : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
  rw [he, Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow]

theorem three_halves_scale_le (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≤ 2 * y) : x ^ (3 / 2 : ℝ) ≤ 3 * y ^ (3 / 2 : ℝ) := by
  have hs : Real.sqrt x ≤ (3 / 2 : ℝ) * Real.sqrt y := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith only [hxy, Real.sq_sqrt hy.le]
  rw [rpow_three_halves_eq x hx, rpow_three_halves_eq y hy]
  calc
    x * Real.sqrt x ≤ (2 * y) * ((3 / 2 : ℝ) * Real.sqrt y) :=
      mul_le_mul hxy hs (Real.sqrt_nonneg x) (by positivity)
    _ = 3 * (y * Real.sqrt y) := by ring

theorem div_three_halves_scale_le (C x y : ℝ) (hC : 0 ≤ C)
    (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ 2 * y) :
    C / y ^ (3 / 2 : ℝ) ≤ 3 * C / x ^ (3 / 2 : ℝ) := by
  apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hy _) (Real.rpow_pos_of_pos hx _)).mpr
  have h := mul_le_mul_of_nonneg_left (three_halves_scale_le x y hx hy hxy) hC
  nlinarith only [h]

theorem div_three_halves_antitone (C x y : ℝ) (hC : 0 ≤ C)
    (hx : 0 < x) (hy : 0 < y) (hyx : y ≤ x) :
    C / x ^ (3 / 2 : ℝ) ≤ C / y ^ (3 / 2 : ℝ) := by
  apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _)).mpr
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy.le hyx (by norm_num)) hC

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ChangeMeasure.FiniteComparison
