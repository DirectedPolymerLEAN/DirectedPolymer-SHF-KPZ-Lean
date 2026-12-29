/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Internal.ConditionalMean.GapBounds.
Original source fingerprint: 2eae05be3cacf66004cb49b41d4a15c7f4565535c00da0a69cec90a9973d04d1.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.SourceProviders.RenewalSpacingKernelBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Bounds for the actual three-dimensional renewal gap

These are algebraic consequences of the already proved collision estimates.
The gap is the existing normalized collision law, on physical positive times.
-/

open DirectedPolymer.Internal.HigherMoments.Critical.Source.Providers
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ConditionalMean
public section

/-- The reciprocal of `x * sqrt x` is the power used by the tail comparison. -/
theorem rpow_neg_three_halves_eq (x : ℝ) (hx : 0 < x) :
    Real.rpow x (-(3 / 2 : ℝ)) = (x * Real.sqrt x)⁻¹ := by
  rw [Real.rpow_eq_pow]
  rw [Real.rpow_neg hx.le]
  have he : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
  rw [he, Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow]

/-- The established lower estimate, normalized by the actual Green function. -/
theorem three_dimensional_gap_lower_weighted (n : ℕ) :
    1 ≤ (64 * (walkCollisionGreenFunction (by decide : 0 < 3)).toReal) *
      threeDimensionalRenewalGap n *
        (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) := by
  have hG : 0 < (walkCollisionGreenFunction (by decide : 0 < 3)).toReal :=
    walkCollisionGreenFunction_toReal_pos (by decide) (by decide)
  have he : (64 * (walkCollisionGreenFunction (by decide : 0 < 3)).toReal) *
      threeDimensionalRenewalGap n =
      64 * walkCollisionProbability (by decide : 0 < 3) n := by
    unfold threeDimensionalRenewalGap
    field_simp [hG.ne']
  rw [he]
  exact three_dimensional_collision_lower_weighted n

/-- The established upper estimate with the same actual normalization. -/
theorem three_dimensional_gap_upper_weighted (n : ℕ) :
    threeDimensionalRenewalGap n *
      (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) ≤
        1458 / (walkCollisionGreenFunction (by decide : 0 < 3)).toReal := by
  have hG : 0 < (walkCollisionGreenFunction (by decide : 0 < 3)).toReal :=
    walkCollisionGreenFunction_toReal_pos (by decide) (by decide)
  unfold threeDimensionalRenewalGap
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (three_dimensional_collision_upper_weighted n) hG.le

/-- A positive-time power upper bound for the actual gap law. -/
theorem three_dimensional_gap_power_upper (n : ℕ+) :
    threeDimensionalRenewalGap n ≤
      (1458 / (walkCollisionGreenFunction (by decide : 0 < 3)).toReal) *
        Real.rpow (n : ℝ) (-(3 / 2 : ℝ)) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr n.pos
  have hK : 0 ≤ threeDimensionalRenewalGap n := (threeDimensionalRenewalGap_pos n n.pos).le
  have hw := three_dimensional_gap_upper_weighted n
  have hbase : (n : ℝ) * Real.sqrt (n : ℝ) ≤
      ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) :=
    mul_le_mul (by linarith only) (Real.sqrt_le_sqrt (by linarith only))
      (Real.sqrt_nonneg _) (by positivity)
  rw [rpow_neg_three_halves_eq _ hn, ← div_eq_mul_inv]
  apply (le_div_iff₀ (mul_pos hn (Real.sqrt_pos.mpr hn))).mpr
  exact (mul_le_mul_of_nonneg_left hbase hK).trans hw

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ConditionalMean
