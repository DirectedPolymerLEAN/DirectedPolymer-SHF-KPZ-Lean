/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Internal.PolymerMomentComparison.ScalarMoments.
Original source fingerprint: 7b4d4a55c8fe39b1b80bc3bb914772ba285bd51c407606f2770f154f117d0e96.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.NormalizedDisorderWeightVariance
public import DirectedPolymer.HigherMoments.Proofs.Critical.SourceTheorems.NormalizedDisorderWeightSpec
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith

/-! Scalar moments needed for the finite polymer/pinning comparison. The mean-one
result is the earlier certified paper theorem; the second moment follows from
Mathlib's extended variance criterion. No original disorder moments are assumed. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.PolymerMomentComparison
public section

theorem measurable_weight (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν) :
    Measurable (normalizedDisorderWeight ν β hExp) := by
  change Measurable (fun y : ℝ => Real.exp ((β : ℝ) * y - cgf id ν (β : ℝ)))
  exact ((measurable_id.const_mul _).sub_const _).exp

theorem weight_memLp_two (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (hχ : normalizedDisorderWeightVariance ν β hExp ≠ ∞) :
    MemLp (normalizedDisorderWeight ν β hExp) 2 ν := by
  have hmean := (normalizedDisorderWeight_spec ν β hExp).2.2
  have he : evariance (normalizedDisorderWeight ν β hExp) ν =
      normalizedDisorderWeightVariance ν β hExp := by
    rw [evariance_eq_lintegral_ofReal, hmean]
    rfl
  apply (evariance_lt_top_iff_memLp
    (normalizedDisorderWeight_spec ν β hExp).2.1.aestronglyMeasurable).mp
  rw [he]
  exact lt_top_iff_ne_top.mpr hχ

theorem integral_weight_sq (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (hχ : normalizedDisorderWeightVariance ν β hExp ≠ ∞) :
    (∫ y, normalizedDisorderWeight ν β hExp y ^ 2 ∂ν) =
      1 + (normalizedDisorderWeightVariance ν β hExp).toReal := by
  have hmean := (normalizedDisorderWeight_spec ν β hExp).2.2
  have he : evariance (normalizedDisorderWeight ν β hExp) ν =
      normalizedDisorderWeightVariance ν β hExp := by
    rw [evariance_eq_lintegral_ofReal, hmean]
    rfl
  have hv : variance (normalizedDisorderWeight ν β hExp) ν =
      (normalizedDisorderWeightVariance ν β hExp).toReal := by
    unfold variance
    rw [he]
  rw [variance_eq_sub (weight_memLp_two ν β hExp hχ), hmean, one_pow] at hv
  change (∫ y, normalizedDisorderWeight ν β hExp y ^ 2 ∂ν) = _
  change (∫ y, normalizedDisorderWeight ν β hExp y ^ 2 ∂ν) - 1 = _ at hv
  linarith only [hv]

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.PolymerMomentComparison
