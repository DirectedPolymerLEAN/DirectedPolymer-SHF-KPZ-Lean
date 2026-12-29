/-
Adapted from the private Path Overlap Lean formalization, LeanPractice.PathOverlap.Frozen.Revised.NormalizedPointToPointPartitionFunctionMax.
Original source fingerprint: 0d57efe3d27f1d412448a3ec0e8a9a83e91a61b930776a2cd0bca6952aded3ce.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.SourceTheorems.NormalizedPartitionFunctionMaxima

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

@[expose] noncomputable def normalizedPointToPointPartitionFunctionMax {d : ℕ} (hd : 0 < d)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
    (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ) : ℝ :=
  (Classical.choose
    (exists_unique_normalized_partition_function_maxima d hd ν β hExp ω N)).2

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
