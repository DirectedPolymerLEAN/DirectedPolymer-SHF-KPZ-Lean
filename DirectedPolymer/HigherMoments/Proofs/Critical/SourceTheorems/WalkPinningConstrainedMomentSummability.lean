/-
Adapted from the private Path Overlap Lean formalization, Drafts.PathOverlap.Frozen.WalkPinningConstrainedMomentSummability.
Original source fingerprint: dace8c4d1233948a39e0dc1545d0171b8e75aaa0eeb15ffdce7ac72800f5cf34.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.ConstrainedPartitionFunction
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.WalkCollisionGreenFunction
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import DirectedPolymer.HigherMoments.Proofs.Critical.SourceProviders.WalkPinningConstrainedMomentSummability

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

theorem walk_pinning_constrained_fractional_moments_summable_at_collision_threshold : (
∀ (d : ℕ) (hd : 0 < d) (_hd3 : 3 ≤ d),
  ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
    Summable (fun N : ℕ+ =>
      (∑ s : WalkSteps d (N : ℕ),
        Real.rpow (walkPinningConstrainedPartitionFunction hd
          (Real.log (1 + (walkCollisionGreenFunction hd).toReal⁻¹)) s) γ) /
        (2 * (d : ℝ)) ^ (N : ℕ))
) :=
by exact DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.walk_pinning_constrained_fractional_moments_summable_at_collision_threshold

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
