/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltOddStartGreenFunction.
Original source fingerprint: 069c04218cf35a35fab063bdc8f5da376f578a75f9915c767797c6c31945f3d6.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.TwoStepTiltOddStartReturnProbability
public import Mathlib.Topology.Instances.ENNReal.Lemmas

open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

@[expose] noncomputable def walkPinningTwoStepTiltOddStartGreenFunction {d : ℕ}
    (hd : 0 < d) (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) : ℝ≥0∞ :=
  ∑' n : ℕ+, ENNReal.ofReal
    (walkPinningTwoStepTiltOddStartReturnProbability hd t ht0 htd (n : ℕ))

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
