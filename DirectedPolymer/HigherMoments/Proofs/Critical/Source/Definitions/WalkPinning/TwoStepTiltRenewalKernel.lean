/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltRenewalKernel.
Original source fingerprint: 74f0ad2b7aa9d90eac77c54f144f02f65e36164ca54ffcb60f341d4b89685fad.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.TwoStepTiltEvenStartGreenFunction
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.TwoStepTiltOddStartGreenFunction

open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

@[expose] noncomputable def walkPinningTwoStepTiltRenewalKernel {d : ℕ}
    (hd : 0 < d) (_hd3 : 3 ≤ d)
    (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹)
    (i j : ℕ) (_hij : i < j) : ℝ :=
  if Even i then
    walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd (j - i) /
      (walkPinningTwoStepTiltEvenStartGreenFunction hd t ht0 htd).toReal
  else
    walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd (j - i) /
      (walkPinningTwoStepTiltOddStartGreenFunction hd t ht0 htd).toReal

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
