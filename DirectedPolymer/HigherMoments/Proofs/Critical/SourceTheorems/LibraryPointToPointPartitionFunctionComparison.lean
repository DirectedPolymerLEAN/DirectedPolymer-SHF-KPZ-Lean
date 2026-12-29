/-
Adapted from the private Path Overlap Lean formalization, Drafts.PathOverlap.Frozen.LibraryPointToPointPartitionFunctionComparison.
Original source fingerprint: 65423c78c8f75934681e8a08b60aa62dbaeab09f02075f65f015593f88fc4dcd.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.ReferenceWalk.SimpleSymmetric
public import DirectedPolymer.Foundations.PointToPointPartitionFunction
public import DirectedPolymer.Foundations.GibbsFactor
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.PointToPointPartitionFunction
import DirectedPolymer.HigherMoments.Proofs.Critical.Source.LibraryComparison.PointToPoint

set_option autoImplicit false
open scoped ENNReal NNReal Classical
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

theorem library_pointToPointPartitionFunction_eq_pointToPointPartitionFunction : (
∀ {d : ℕ+} (β : ℝ)
    (ω : ℕ+ × DirectedPolymer.LatticeSite d → ℝ) (n : ℕ)
    (y : DirectedPolymer.LatticeSite d),
  DirectedPolymer.pointToPointPartitionFunction
    (DirectedPolymer.simpleSymmetricStepDistribution d)
    (DirectedPolymer.gibbsFactor (β : ℝ) ω) 0 n (Nat.zero_le n) 0 y =
  ENNReal.ofReal (DirectedPolymer.Internal.HigherMoments.Critical.Source.pointToPointPartitionFunction d.property β ω n y)
) :=
by exact DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.library_pointToPointPartitionFunction_eq_pointToPointPartitionFunction

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
