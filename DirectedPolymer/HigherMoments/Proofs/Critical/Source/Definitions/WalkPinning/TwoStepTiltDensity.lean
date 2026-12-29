/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltDensity.
Original source fingerprint: e4474a93273d319b8d5afe084bc9dc3b81b047f9f16291fd864e37f06f20f1ef.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.TwoStepTiltPairFactor
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open scoped BigOperators Classical
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

@[expose] noncomputable def walkPinningTwoStepTiltDensity {d N : ℕ}
    (_hd : 0 < d) (t : ℝ) (_ht0 : 0 ≤ t) (_htd : t < (2 * (d : ℝ))⁻¹)
    (s : WalkSteps d N) : ℝ :=
  ∏ k : Fin (N / 2),
    walkPinningTwoStepTiltPairFactor t
      (s ⟨2 * k.val, by omega⟩) (s ⟨2 * k.val + 1, by omega⟩)

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
