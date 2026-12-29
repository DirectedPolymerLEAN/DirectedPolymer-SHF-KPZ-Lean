/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Internal.TimeWindow.Monotonicity.
Original source fingerprint: 8fd42938ba09952a8b4e9a785b74e0079aeffd8f0aa3626fe35aec535ad1f11a.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.RenewalComparison.Count
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.TwoStepTiltExpectation
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.RenewalConstrainedPartitionFunction
import DirectedPolymer.HigherMoments.Proofs.Critical.Source.WalkPinningTwoStepTiltLaws
import DirectedPolymer.HigherMoments.Proofs.Critical.Source.WalkPinningCoarseGraining

/-! The count penalty is antitone, and the actual tilted constrained average is
nonnegative. The finite weighted-sum argument is the same one already used by the
private helper in `Internal/TwoStepTilt/RenewalNormalization`. -/

open scoped BigOperators Classical
open MeasureTheory
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.TimeWindow
public section

theorem count_transform_antitone_penalty (K : PMF ℕ+) (N : ℕ) :
    Antitone (fun a : ℝ => renewalCountLaplaceTransform K a N) := by
  let : MeasurableSpace ℕ+ := ⊤
  intro a b hab
  unfold renewalCountLaplaceTransform
  apply integral_mono (RenewalComparison.renewal_count_penalty_integrable K b N)
    (RenewalComparison.renewal_count_penalty_integrable K a N)
  intro r
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hab) (Nat.cast_nonneg _))

theorem tilted_constrained_nonneg {d N : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ walkPinningTwoStepTiltExpectation hd t ht0 htd
      (fun s : WalkSteps d N => walkPinningRenewalConstrainedPartitionFunction hd hd3 z s) := by
  unfold walkPinningTwoStepTiltExpectation
  apply div_nonneg
  · exact Finset.sum_nonneg (fun s _ =>
      mul_nonneg (twoStepTiltDensity_pos hd t ht0 htd s).le
        (walkPinningRenewalConstrainedPartitionFunction_nonneg hd hd3 hz s))
  · positivity

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.TimeWindow
