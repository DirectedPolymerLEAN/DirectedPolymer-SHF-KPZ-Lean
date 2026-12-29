/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.LibraryComparison.PointToPlane.
Original source fingerprint: 163fcb30e7e8712125df475156a133d281c874dd110e0095feff068b22327221.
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

theorem library_pointToPlanePartitionFunction_eq_partitionFunction : (
∀ {d : ℕ+} (β : ℝ)
    (ω : ℕ+ × DirectedPolymer.LatticeSite d → ℝ) (n : ℕ),
  DirectedPolymer.pointToPlanePartitionFunction
    (DirectedPolymer.simpleSymmetricStepDistribution d)
    (DirectedPolymer.gibbsFactor (β : ℝ) ω) 0 n (Nat.zero_le n) 0 =
  ENNReal.ofReal (DirectedPolymer.Internal.HigherMoments.Critical.Source.partitionFunction d.property β ω n)
) := by
  exact LibraryComparison.pointToPlane_comparison

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary
