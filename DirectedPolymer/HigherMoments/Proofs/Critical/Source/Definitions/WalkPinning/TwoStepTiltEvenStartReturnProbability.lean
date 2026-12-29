/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltEvenStartReturnProbability.
Original source fingerprint: d53307ce29716802d88ae5cf512276ada739b6b99f5176680b718db1b5121092.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.TwoStepTiltExpectation

open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

@[expose] noncomputable def walkPinningTwoStepTiltEvenStartReturnProbability {d : ℕ}
    (hd : 0 < d) (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (n : ℕ) : ℝ :=
  walkPinningTwoStepTiltExpectation hd t ht0 htd
    (fun s : WalkSteps d n =>
      simpleWalkTransitionProbability hd n (walkPositionAt hd s n le_rfl))

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
