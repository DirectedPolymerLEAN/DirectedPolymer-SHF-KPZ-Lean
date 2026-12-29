/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.LibraryComparison.PointToPoint.
Original source fingerprint: 1bf388e046a6edda1c809f815fcff79ce8ed2e54e3e2445214dad05d4d135f2c.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.LibraryComparison.SimpleSymmetricPartitionFunctions

set_option autoImplicit false
open scoped ENNReal NNReal Classical
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary
public section

theorem library_pointToPointPartitionFunction_eq_pointToPointPartitionFunction : (
∀ {d : ℕ+} (β : ℝ)
    (ω : ℕ+ × DirectedPolymer.LatticeSite d → ℝ) (n : ℕ)
    (y : DirectedPolymer.LatticeSite d),
  DirectedPolymer.pointToPointPartitionFunction
    (DirectedPolymer.simpleSymmetricStepDistribution d)
    (DirectedPolymer.gibbsFactor (β : ℝ) ω) 0 n (Nat.zero_le n) 0 y =
  ENNReal.ofReal (DirectedPolymer.Internal.HigherMoments.Critical.Source.pointToPointPartitionFunction d.property β ω n y)
) := by
  exact LibraryComparison.pointToPoint_comparison

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary
