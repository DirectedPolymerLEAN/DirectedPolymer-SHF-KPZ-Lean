/-
Adapted from the private Path Overlap Lean formalization, Drafts.PathOverlap.Frozen.NormalizedPartitionFunctionMaxima.
Original source fingerprint: b468a4a89f62aea64e6e0f620692708815301cbf6873603fa7c9dba1bdfc7b41.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.RevisedDefinitions
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.NormalizedPartitionFunction
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.PointToPointPartitionFunction
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.NormalizedPointToPointPartitionFunction
import DirectedPolymer.HigherMoments.Proofs.Critical.SourceProviders.NormalizedPartitionFunctionMaxima

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

theorem exists_unique_normalized_partition_function_maxima : (
∀ (d : ℕ) (hd : 0 < d)
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
  (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ),
  ∃! m : ℝ × ℝ,
    (∀ n : ℕ, n ≤ N → normalizedPartitionFunction hd ν β hExp ω n ≤ m.1) ∧
    (∃ n : ℕ, n ≤ N ∧ normalizedPartitionFunction hd ν β hExp ω n = m.1) ∧
    (∀ n : ℕ, n ≤ N → ∀ x : LatticeSite d,
      normalizedPointToPointPartitionFunction hd ν β hExp ω n x ≤ m.2) ∧
    (∃ n : ℕ, n ≤ N ∧ ∃ x : LatticeSite d,
      normalizedPointToPointPartitionFunction hd ν β hExp ω n x = m.2)
) :=
by exact DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.exists_unique_normalized_partition_function_maxima

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
