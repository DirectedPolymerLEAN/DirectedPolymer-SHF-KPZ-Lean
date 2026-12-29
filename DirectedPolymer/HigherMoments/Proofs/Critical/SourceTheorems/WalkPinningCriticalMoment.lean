/-
Adapted from the private Path Overlap Lean formalization, Drafts.PathOverlap.Frozen.WalkPinningCriticalMoment.
Original source fingerprint: 63e77f53fb60de32e45d58d806a3fc0ce380f3aea2a56a298988e1cb19f7688a.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.PartitionFunction
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.WalkCollisionGreenFunction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import DirectedPolymer.HigherMoments.Proofs.Critical.SourceProviders.WalkPinningCriticalMoment

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source
public section

theorem uniform_walk_pinning_fractional_moment_at_collision_threshold : (
∀ (d : ℕ) (hd : 0 < d) (_hd3 : 3 ≤ d),
  ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∃ C : ℝ, 0 < C ∧
    ∀ N : ℕ,
      (∑ s : WalkSteps d N, Real.rpow
        (walkPinningPartitionFunction hd
          (Real.log (1 + (walkCollisionGreenFunction hd).toReal⁻¹)) s) γ) /
        (2 * (d : ℝ)) ^ N ≤ C
) :=
by exact DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.uniform_walk_pinning_fractional_moment_at_collision_threshold

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source
