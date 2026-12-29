/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.WalkPinning.MarkedWeight.
Original source fingerprint: a61e6cffb13d99f7ee2b8009e195772276b75171802746805013dd1d65c6e415.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.TransitionProbability
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.WalkCollisionGreenFunction
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.PreviousMarkedTime

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

@[expose] noncomputable def walkPinningMarkedWeight {d N : ℕ}
    (hd : 0 < d) (_hd3 : 3 ≤ d) (z : ℝ) (s : WalkSteps d N)
    (A : Finset ↥(Finset.Icc (1 : ℕ) N)) : ℝ :=
  ∏ k ∈ A,
    (z / (walkCollisionGreenFunction hd).toReal) *
      simpleWalkTransitionProbability hd
        (k.val - (walkPinningPreviousMarkedTime A k).val)
        (walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 -
          walkPositionAt hd s (walkPinningPreviousMarkedTime A k).val
            (Nat.le_of_lt_succ (walkPinningPreviousMarkedTime A k).isLt))
end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
