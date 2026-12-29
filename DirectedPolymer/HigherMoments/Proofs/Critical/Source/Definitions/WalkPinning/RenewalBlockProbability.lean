/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.WalkPinning.RenewalBlockProbability.
Original source fingerprint: 8b7cc7e6d9944719310b0ef6e4125a19ea4c11e9ae9c02fb4bb7d60ebf2cce79.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.PreviousMarkedTime
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.VisitedBlocks
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.WalkCollisionProbability
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.WalkCollisionGreenFunction

open scoped BigOperators Classical Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

@[expose] noncomputable def walkPinningRenewalBlockProbability {d : ℕ}
    (hd : 0 < d) (_hd3 : 3 ≤ d) (N : ℕ) (L : ℕ+)
    (I : Finset ℕ+) : ℝ :=
  ∑ A : Finset ↥(Finset.Icc (1 : ℕ) N),
    if A.sup (fun k => k.val) = N ∧ walkPinningVisitedBlocks L A = I then
      ∏ k ∈ A,
        walkCollisionProbability hd (k.val - (walkPinningPreviousMarkedTime A k).val) /
          (walkCollisionGreenFunction hd).toReal
    else 0
end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
