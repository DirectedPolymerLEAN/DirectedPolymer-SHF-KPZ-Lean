/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.NormalizedLibraryComparison.PointToPlane.
Original source fingerprint: b6f7fb6918b9da7a266f9f229b540cc3b19000136936f5d90d16c42f76819ec6.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.RandomEnvironment.NormalizedPointToPlanePartitionFunction
public import DirectedPolymer.RandomEnvironment.NormalizedPointToPointPartitionFunction
public import DirectedPolymer.Foundations.PointToPlanePartitionFunction
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.LibraryComparison
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.NormalizedPartitionFunction
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.NormalizedPointToPointPartitionFunction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary
public section

theorem library_normalizedPointToPlanePartitionFunction_eq_normalizedPartitionFunction : (
∀ {d : ℕ+} (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp ((β : ℝ) * r)) ν)
  (ω : ℕ+ × DirectedPolymer.LatticeSite d → ℝ) (n : ℕ),
  DirectedPolymer.normalizedPointToPlanePartitionFunction
    (DirectedPolymer.simpleSymmetricStepDistribution d) ν (β : ℝ) hExp
    ω 0 n (Nat.zero_le n) 0 =
  ENNReal.ofReal (DirectedPolymer.Internal.HigherMoments.Critical.Source.normalizedPartitionFunction d.property ν β hExp ω n)
) := by
  intro d ν _ β hExp ω n
  change (∑' y, ENNReal.ofReal (Real.exp (-(n : ℝ) * cgf id ν (β : ℝ))) *
    DirectedPolymer.pointToPointPartitionFunction (DirectedPolymer.simpleSymmetricStepDistribution d)
      (DirectedPolymer.gibbsFactor (β : ℝ) ω) 0 n (Nat.zero_le n) 0 y) = _
  rw [ENNReal.tsum_mul_left]
  change ENNReal.ofReal (Real.exp (-(n : ℝ) * cgf id ν (β : ℝ))) *
    DirectedPolymer.pointToPlanePartitionFunction (DirectedPolymer.simpleSymmetricStepDistribution d)
      (DirectedPolymer.gibbsFactor (β : ℝ) ω) 0 n (Nat.zero_le n) 0 = _
  rw [DirectedPolymer.Internal.HigherMoments.Critical.Source.library_pointToPlanePartitionFunction_eq_partitionFunction]
  exact (ENNReal.ofReal_mul (Real.exp_pos _).le).symm

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary
