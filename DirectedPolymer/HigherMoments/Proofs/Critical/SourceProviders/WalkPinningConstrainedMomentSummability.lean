/-
Adapted from the private Path Overlap Lean formalization, Drafts.PathOverlap.Providers.WalkPinningConstrainedMomentSummability.
Original source fingerprint: 0ffaac929951f822325d5d2153792a2d3f9a0e8862646811684e930f0fbc6d70.
The finite exponential-weight calculations also admit signed real beta;
their proofs never use nonnegativity of beta. All other definitions and proof terms are retained;
module paths and the internal namespace are relocated, with narrowly
documented unused imports removed. Original project credit is retained; no source-project license is asserted.
-/
module

public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.WalkPinning.ConstrainedPartitionFunction
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Definitions.Revised.WalkCollisionGreenFunction
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.ConstrainedSummability.ThreeDimensionalAssembly
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.Internal.ConstrainedSummability.StraddlingSummability
import DirectedPolymer.HigherMoments.Proofs.Critical.SourceTheorems.WalkPinningThreeDimensionalChangeMeasureEstimate
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary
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
by
  intro d hd hd3
  by_cases h : d = 3
  · subst d
    refine ⟨6 / 7, by norm_num, by norm_num, ?_⟩
    have hs := DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ConstrainedSummability.three_dimensional_constrained_moments_summable_of_change_measure
      (DirectedPolymer.Internal.HigherMoments.Critical.Source.walk_pinning_three_dimensional_change_measure_estimate (6 / 7) (by norm_num) (by norm_num))
    simpa only [Nat.cast_ofNat, show 2 * (3 : ℝ) = 6 by norm_num] using hs
  · refine ⟨9 / 10, by norm_num, by norm_num, ?_⟩
    exact DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.ConstrainedSummability.constrained_fractional_moments_summable_four_plus hd (by omega)

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary
