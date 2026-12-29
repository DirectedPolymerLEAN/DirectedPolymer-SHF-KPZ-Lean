/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltEvenStartGreenFunction.
Original source fingerprint: 65efad59ffb6b8d694b9eb55fd70bb486dbf349fe4db440cf9ce58f1f3e1ba63.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.TwoStepTiltEvenStartReturnProbability
public import Mathlib.Topology.Instances.ENNReal.Lemmas

open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

@[expose] noncomputable def walkPinningTwoStepTiltEvenStartGreenFunction {d : ℕ}
    (hd : 0 < d) (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) : ℝ≥0∞ :=
  ∑' n : ℕ+, ENNReal.ofReal
    (walkPinningTwoStepTiltEvenStartReturnProbability hd t ht0 htd (n : ℕ))

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
