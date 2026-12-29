/-
Adapted from the private Path Overlap Lean formalization, Drafts.PathOverlap.Frozen.WalkPinningTwoStepTiltChangeOfMeasureBound.
Original source fingerprint: 30ca310251c2a386edad987fad45407799cc4faa10c10a20cfa56dac00a42b87.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.SourceProviders.WalkPinningTwoStepTiltChangeOfMeasureBound
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.TwoStepTiltExpectation
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.RenewalConstrainedPartitionFunction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators Classical ENNReal
open Filter
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

theorem walk_pinning_two_step_tilt_change_of_measure_bound :
    ∀ {d : ℕ} (hd : 0 < d) (hd4 : 4 ≤ d),
    ∀ (γ : ℝ), 0 < γ → γ < 1 →
    ∃ C : ℝ, 0 < C ∧
      ∃ δ : ℝ, 0 < δ ∧
        ∀ (t : ℝ) (ht : 0 < t) (htd : t < (2 * (d : ℝ))⁻¹),
          t < δ →
            ∀ (z : ℝ), 1 < z → ∀ (N : ℕ), 0 < N →
              (∑ s : WalkSteps d N,
                Real.rpow
                  (walkPinningRenewalConstrainedPartitionFunction hd
                    (Nat.le_trans (Nat.le_succ 3) hd4) z s) γ) /
                  (2 * (d : ℝ)) ^ N ≤
                Real.exp (C * (N : ℝ) * t ^ 2) *
                  Real.rpow
                    (walkPinningTwoStepTiltExpectation hd t ht.le htd
                      (fun s : WalkSteps d N =>
                        walkPinningRenewalConstrainedPartitionFunction hd
                          (Nat.le_trans (Nat.le_succ 3) hd4) z s)) γ :=
by exact DirectedPolymer.Internal.HigherMoments.Critical.Source.Providers.walk_pinning_two_step_tilt_change_of_measure_bound
end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
