/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Internal.ConditionalMean.QuadraticMeanDecomposition.
Original source fingerprint: b8c5bd6fabadd716a32d08964de4073e637cf06ca10fa1f4766c221bbe4897ba.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.ConditionalMean.PatternCovariance
import Mathlib.Tactic

/-! The actual negative quadratic mean is the sum of its selected-interval means. -/

open scoped BigOperators Classical
open DirectedPolymer.Internal.HigherMoments.Critical.Source.Providers
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ConditionalMean
public section

/-- Finite linearity expands a negative quadratic mean into its covariances. -/
theorem tilted_negative_quadratic_as_covariances {d N : ℕ} (hd : 0 < d)
    (a : Fin (N + 1)) (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ k ∈ A, a.val < k.val) (M : Fin N → Fin N → ℝ) :
    walkPinningTiltedExpectation hd a A hA
        (fun s => -(∑ p : Fin N × Fin N, M p.1 p.2 * realStepDot (s p.1) (s p.2))) =
      ∑ p : Fin N × Fin N, (-M p.1 p.2) *
        walkPinningTiltedExpectation hd a A hA (fun s => realStepDot (s p.1) (s p.2)) := by
  calc
    _ = -walkPinningTiltedExpectation hd a A hA
        (fun s => ∑ p : Fin N × Fin N, M p.1 p.2 * realStepDot (s p.1) (s p.2)) := by
      simpa only [neg_one_mul] using tilted_expectation_const_mul hd a A hA (-1)
        (fun s => ∑ p : Fin N × Fin N, M p.1 p.2 * realStepDot (s p.1) (s p.2))
    _ = -(∑ p : Fin N × Fin N, M p.1 p.2 *
        walkPinningTiltedExpectation hd a A hA (fun s => realStepDot (s p.1) (s p.2))) := by
      rw [tilted_expectation_sum]
      simp_rw [tilted_expectation_const_mul]
    _ = _ := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro p _
      ring

/-- Each selected meeting contributes precisely its own positive-gap quadratic
mean. The original pattern law includes freely evolving unselected increments. -/
theorem tilted_quadratic_mean_eq_sum_singletons {N : ℕ}
    (a : Fin (N + 1)) (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ k ∈ A, a.val < k.val) (M : Fin N → Fin N → ℝ) (hMd : ∀ i, M i i = 0) :
    let E (k : ↥A) := walkPinningTiltedExpectation (by decide : 0 < 3)
      (max a (walkPinningPreviousMarkedTime A k.val)) {k.val}
      (by
        intro l hl
        have he : l = k.val := Finset.mem_singleton.mp hl
        subst l
        exact max_lt (hA k.val k.property) (walkPinningPreviousMarkedTime_lt A k.val))
    walkPinningTiltedExpectation (by decide : 0 < 3) a A hA
        (fun s => -(∑ p : Fin N × Fin N, M p.1 p.2 * realStepDot (s p.1) (s p.2))) =
      ∑ k : ↥A, E k
        (fun s => -(∑ p : Fin N × Fin N, M p.1 p.2 * realStepDot (s p.1) (s p.2))) := by
  dsimp only
  rw [tilted_negative_quadratic_as_covariances]
  simp_rw [tilted_negative_quadratic_as_covariances]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.1 = p.2
  · rw [hp, hMd]
    simp only [neg_zero, zero_mul, Finset.sum_const_zero]
  · rw [tilted_expectation_step_dot_eq_marked_sum a A hA p.1 p.2 hp,
      ← Finset.sum_coe_sort A, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [tilted_expectation_singleton_dot (by decide) _ _ _ p.1 p.2 hp]
    simp only [Fin.val_max]

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ConditionalMean
