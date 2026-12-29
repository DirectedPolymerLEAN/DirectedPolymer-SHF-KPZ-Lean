/-
Adapted from the private Path Overlap Lean formalization, Drafts.PathOverlap.Frozen.LibraryPointToPlanePartitionFunctionComparison.
Original source fingerprint: b8d1290e7ebe629a204fed7a24c80746eb1163f55b8898bbcd519b120795020d.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.ReferenceWalk.SimpleSymmetric
public import DirectedPolymer.Foundations.PointToPlanePartitionFunction
public import DirectedPolymer.Foundations.GibbsFactor
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.PartitionFunction
import DirectedPolymer.HigherMoments.Proofs.Critical.Source.LibraryComparison.PointToPlane

set_option autoImplicit false
open scoped ENNReal NNReal Classical
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

theorem library_pointToPlanePartitionFunction_eq_partitionFunction : (
∀ {d : ℕ+} (β : ℝ)
    (ω : ℕ+ × DirectedPolymer.LatticeSite d → ℝ) (n : ℕ),
  DirectedPolymer.pointToPlanePartitionFunction
    (DirectedPolymer.simpleSymmetricStepDistribution d)
    (DirectedPolymer.gibbsFactor (β : ℝ) ω) 0 n (Nat.zero_le n) 0 =
  ENNReal.ofReal (DirectedPolymer.Internal.HigherMoments.Critical.Source.partitionFunction d.property β ω n)
) :=
by exact DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.library_pointToPlanePartitionFunction_eq_partitionFunction

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
