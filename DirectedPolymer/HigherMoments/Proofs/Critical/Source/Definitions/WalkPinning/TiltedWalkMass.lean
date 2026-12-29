/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.WalkPinning.TiltedWalkMass.
Original source fingerprint: 87358f989023dd2f895bde5067d7c80ecc308b9ea2d13f2fd0f985c5c579bad6.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.TransitionProbability
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.PreviousMarkedTime
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.WalkCollisionProbability

open scoped BigOperators Classical Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

@[expose] noncomputable def walkPinningTiltedWalkMass {d N : ℕ}
    (hd : 0 < d) (a : Fin (N + 1))
    (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (_hA : ∀ k ∈ A, a.val < k.val) (s : WalkSteps d N) : ℝ :=
  let previous (k : ↥(Finset.Icc (1 : ℕ) N)) : Fin (N + 1) :=
    max a (walkPinningPreviousMarkedTime A k)
  (∏ k ∈ A,
    simpleWalkTransitionProbability hd (k.val - (previous k).val)
      (walkPositionAt hd s k.val (Finset.mem_Icc.mp k.property).2 -
        walkPositionAt hd s (previous k).val
          (Nat.le_of_lt_succ (previous k).isLt)) /
      walkCollisionProbability hd (k.val - (previous k).val)) /
    (2 * (d : ℝ)) ^ N
end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
