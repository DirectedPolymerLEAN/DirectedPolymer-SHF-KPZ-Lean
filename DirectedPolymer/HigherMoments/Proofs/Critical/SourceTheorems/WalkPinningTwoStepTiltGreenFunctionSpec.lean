/-
Adapted from the private Path Overlap Lean formalization, Drafts.PathOverlap.Frozen.WalkPinningTwoStepTiltGreenFunctionSpec.
Original source fingerprint: 251d542aba253c116eaee532d7d81dbf647e1cf7a3c96e1d64e5cec3ff07e52a.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.SourceProviders.WalkPinningTwoStepTiltGreenFunctionSpec
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.TwoStepTiltEvenStartGreenFunction
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.TwoStepTiltOddStartGreenFunction

open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

theorem walk_pinning_two_step_tilt_green_functions_pos_finite {d : ℕ} (hd : 0 < d) (hd3 : 3 ≤ d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) :
    0 < walkPinningTwoStepTiltEvenStartGreenFunction hd t ht0 htd ∧
      walkPinningTwoStepTiltEvenStartGreenFunction hd t ht0 htd ≠ ∞ ∧
      0 < walkPinningTwoStepTiltOddStartGreenFunction hd t ht0 htd ∧
      walkPinningTwoStepTiltOddStartGreenFunction hd t ht0 htd ≠ ∞ :=
by exact DirectedPolymer.Internal.HigherMoments.Critical.Source.Providers.walk_pinning_two_step_tilt_green_functions_pos_finite hd hd3 t ht0 htd

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
