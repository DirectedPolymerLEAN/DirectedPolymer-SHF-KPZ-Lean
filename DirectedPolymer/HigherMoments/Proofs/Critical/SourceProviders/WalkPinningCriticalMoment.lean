/-
Adapted from the private Path Overlap Lean formalization, Drafts.PathOverlap.Providers.WalkPinningCriticalMoment.
Original source fingerprint: 3eea5801e10f327c8c33dfd14d5d710d6a498f254f7c7b042185eed2fe935bae.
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
public import DirectedPolymer.HigherMoments.Proofs.Critical.Source.WalkPinningMomentSummability
import DirectedPolymer.HigherMoments.Proofs.Critical.SourceTheorems.WalkPinningConstrainedMomentSummability
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical NNReal ENNReal Topology
namespace DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary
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
by
  intro d hd hd3
  obtain ⟨γ, hγ, hγ1, hs⟩ := DirectedPolymer.Internal.HigherMoments.Critical.Source.walk_pinning_constrained_fractional_moments_summable_at_collision_threshold d hd hd3
  have hh : 0 ≤ Real.log (1 + (walkCollisionGreenFunction hd).toReal⁻¹) :=
    Real.log_nonneg (le_add_of_nonneg_right (inv_nonneg.mpr ENNReal.toReal_nonneg))
  obtain ⟨C, hC, hbound⟩ := DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary.uniform_free_moments_of_summable_constrained
    hd hh hγ hγ1.le hs
  exact ⟨γ, hγ, hγ1, C, hC, hbound⟩

end
end DirectedPolymer.Internal.HigherMoments.Critical.Source.Auxiliary
