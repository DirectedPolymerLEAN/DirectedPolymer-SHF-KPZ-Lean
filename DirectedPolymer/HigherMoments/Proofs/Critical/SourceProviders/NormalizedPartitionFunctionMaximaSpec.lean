/-
Adapted from the private Path Overlap Lean formalization, Drafts.PathOverlap.Providers.NormalizedPartitionFunctionMaximaSpec.
Original source fingerprint: 4b27fbf881e029a44b9b341e6876c47a6b85cfa39150e460b571c8d86118c393.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.SourceTheorems.NormalizedPartitionFunctionMaxima
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.NormalizedPartitionFunctionMax
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.NormalizedPointToPointPartitionFunctionMax

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary
public section

theorem normalizedPartitionFunctionMaxima_spec : (
∀ (d : ℕ) (hd : 0 < d)
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp ((β : ℝ) * y)) ν)
  (ω : ℕ+ × LatticeSite d → ℝ) (N : ℕ),
  let m : ℝ × ℝ :=
    (normalizedPartitionFunctionMax hd ν β hExp ω N,
      normalizedPointToPointPartitionFunctionMax hd ν β hExp ω N)
  ((∀ n : ℕ, n ≤ N → normalizedPartitionFunction hd ν β hExp ω n ≤ m.1) ∧
      (∃ n : ℕ, n ≤ N ∧ normalizedPartitionFunction hd ν β hExp ω n = m.1) ∧
      (∀ n : ℕ, n ≤ N → ∀ x : LatticeSite d,
        normalizedPointToPointPartitionFunction hd ν β hExp ω n x ≤ m.2) ∧
      (∃ n : ℕ, n ≤ N ∧ ∃ x : LatticeSite d,
        normalizedPointToPointPartitionFunction hd ν β hExp ω n x = m.2)) ∧
    ∀ y : ℝ × ℝ,
      ((∀ n : ℕ, n ≤ N → normalizedPartitionFunction hd ν β hExp ω n ≤ y.1) ∧
      (∃ n : ℕ, n ≤ N ∧ normalizedPartitionFunction hd ν β hExp ω n = y.1) ∧
      (∀ n : ℕ, n ≤ N → ∀ x : LatticeSite d,
        normalizedPointToPointPartitionFunction hd ν β hExp ω n x ≤ y.2) ∧
      (∃ n : ℕ, n ≤ N ∧ ∃ x : LatticeSite d,
        normalizedPointToPointPartitionFunction hd ν β hExp ω n x = y.2)) → y = m
) := by
  intro d hd ν _ β hExp ω N
  exact Classical.choose_spec
    (exists_unique_normalized_partition_function_maxima d hd ν β hExp ω N)

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary
