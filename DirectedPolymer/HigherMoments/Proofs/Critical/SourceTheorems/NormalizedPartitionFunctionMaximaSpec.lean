/-
Adapted from the private Path Overlap Lean formalization, Drafts.PathOverlap.Frozen.NormalizedPartitionFunctionMaximaSpec.
Original source fingerprint: f2d8d405e7ba5ba80d987eb02b582b5813d0736e32b53b124ea79346853b5e8c.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.SourceTheorems.NormalizedPartitionFunctionMaxima
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.NormalizedPartitionFunctionMax
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.NormalizedPointToPointPartitionFunctionMax
import DirectedPolymer.HigherMoments.Proofs.Critical.SourceProviders.NormalizedPartitionFunctionMaximaSpec

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal Topology
universe u
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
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
) :=
by exact DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.normalizedPartitionFunctionMaxima_spec

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
