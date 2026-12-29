/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltPairFactor.
Original source fingerprint: b46f3b1e842274d60026dbe77cfcd44ed677c6bfec53feca9700c0b2b82b2f82.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.TransitionProbability

open scoped BigOperators Classical
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

@[expose] noncomputable def walkPinningTwoStepTiltPairFactor {d : ℕ}
    (t : ℝ) (a b : Fin d × Bool) : ℝ :=
  if b = a then 1 + t else if b = (a.1, !a.2) then 1 - t else 1

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
