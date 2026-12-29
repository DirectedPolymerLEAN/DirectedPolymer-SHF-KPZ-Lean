/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltExpectation.
Original source fingerprint: de37ad758189e15d6485329f8a9fa7b69372adec3c914f70385e182dfb448554.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.TwoStepTiltDensity

open scoped BigOperators Classical
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

@[expose] noncomputable def walkPinningTwoStepTiltExpectation {d N : ℕ}
    (hd : 0 < d) (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (F : WalkSteps d N → ℝ) : ℝ :=
  (∑ s : WalkSteps d N, walkPinningTwoStepTiltDensity hd t ht0 htd s * F s) /
    (2 * (d : ℝ)) ^ N

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
