module

public import DirectedPolymer.SharpSecondMoments.Proofs.Walk

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal.SharpSecondMoments.Providers
public section

theorem referenceWalk_collision_moment_monotone_and_iSup : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (χ : ℝ≥0∞),
  let M : ℕ → ℝ≥0∞ := fun n =>
    ∑' a : PathIncrements d n, ∑' b : PathIncrements d n,
      referencePathProbability p a * referencePathProbability p b *
        (1 + χ) ^ pathCollisionLocalTime n a b
  Monotone M ∧ (⨆ n : ℕ, M n) = (1 - χ * referenceWalkCollisionGreenFunction p)⁻¹
) := by
  exact DirectedPolymer.Internal.SharpSecondMoments.Proofs.referenceWalk_collision_moment_monotone_and_iSup

end
end DirectedPolymer.Internal.SharpSecondMoments.Providers
