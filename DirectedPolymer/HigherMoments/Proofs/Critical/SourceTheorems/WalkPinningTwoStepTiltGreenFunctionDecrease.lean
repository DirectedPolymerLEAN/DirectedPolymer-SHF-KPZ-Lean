/-
Adapted from the private Path Overlap Lean formalization, Drafts.PathOverlap.Frozen.WalkPinningTwoStepTiltGreenFunctionDecrease.
Original source fingerprint: ad112bfcb5e2c7865e01a01740aa9f9afaface68d365f5870a6b4031529dd866.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.SourceProviders.WalkPinningTwoStepTiltGreenFunctionDecrease
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.TwoStepTiltEvenStartGreenFunction
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.TwoStepTiltOddStartGreenFunction
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.WalkCollisionGreenFunction

open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

theorem walk_pinning_two_step_tilt_green_functions_decrease :
    ∀ {d : ℕ} (hd : 0 < d) (_hd4 : 4 ≤ d),
    ∃ c : ℝ, 0 < c ∧
      ∃ δ : ℝ, 0 < δ ∧
        ∀ (t : ℝ) (ht : 0 < t) (htd : t < (2 * (d : ℝ))⁻¹),
          t < δ →
            (walkPinningTwoStepTiltEvenStartGreenFunction hd t ht.le htd).toReal <
                (walkPinningTwoStepTiltOddStartGreenFunction hd t ht.le htd).toReal ∧
              (walkPinningTwoStepTiltOddStartGreenFunction hd t ht.le htd).toReal ≤
                (1 - c * t) * (walkCollisionGreenFunction hd).toReal :=
by exact DirectedPolymer.Internal.HigherMoments.Critical.Source.Providers.walk_pinning_two_step_tilt_green_functions_decrease

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
