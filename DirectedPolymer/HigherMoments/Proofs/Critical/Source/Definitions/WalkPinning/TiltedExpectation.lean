/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.WalkPinning.TiltedExpectation.
Original source fingerprint: f2e791c0c4804ec07a3661fd4740a9e2644d9b7bdc40df730bd74cc058028ff9.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.TiltedWalkMass

open scoped BigOperators Classical Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

@[expose] noncomputable def walkPinningTiltedExpectation {d N : ℕ}
    (hd : 0 < d) (a : Fin (N + 1))
    (A : Finset ↥(Finset.Icc (1 : ℕ) N))
    (hA : ∀ k ∈ A, a.val < k.val) (F : WalkSteps d N → ℝ) : ℝ :=
  ∑ s : WalkSteps d N, walkPinningTiltedWalkMass hd a A hA s * F s
end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
