/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.WalkPinning.TwoStepTiltOddStartReturnProbability.
Original source fingerprint: 31a3aab7344e58cf2e78913eafce36c1ba2b1cfb125400533dd5cb6d39e41b77.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.TwoStepTiltExpectation
import Mathlib.Tactic

open scoped BigOperators Classical ENNReal
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

@[expose] noncomputable def walkPinningTwoStepTiltOddStartReturnProbability {d : ℕ}
    (hd : 0 < d) (t : ℝ) (ht0 : 0 ≤ t) (htd : t < (2 * (d : ℝ))⁻¹) (n : ℕ) : ℝ :=
  walkPinningTwoStepTiltExpectation hd t ht0 htd
    (fun s : WalkSteps d (n + 1) =>
      if walkPositionAt hd s 1 (by omega) =
          (fun i : Fin d => if i = (⟨0, hd⟩ : Fin d) then (1 : ℤ) else 0) then
        simpleWalkTransitionProbability hd n
          (walkPositionAt hd s (n + 1) le_rfl - walkPositionAt hd s 1 (by omega))
      else 0) /
    walkPinningTwoStepTiltExpectation hd t ht0 htd
      (fun s : WalkSteps d (n + 1) =>
        if walkPositionAt hd s 1 (by omega) =
            (fun i : Fin d => if i = (⟨0, hd⟩ : Fin d) then (1 : ℤ) else 0) then
          1
        else 0)

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
