module

public import DirectedPolymer.WeightedCollisionSummability.Proofs.Comparison

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
namespace DirectedPolymer.Internal.WeightedCollisionSummability.Providers
public section

theorem referenceWalkCollisionProbability_rpow_summable_iff_of_memLp : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (q : ℝ)
  (hL2 : ∀ b : Fin d.val,
    MemLp (fun z : LatticeSite d => (z b : ℝ)) 2 p.toMeasure),
  let d' := stepDistributionSupportAffineDimension p
  Summable (fun n : ℕ+ =>
    Real.rpow (n : ℝ) q *
      (referenceWalkCollisionProbability p (n : ℕ)).toReal) ↔
    q < (d' : ℝ) / 2 - 1
) := by
  exact DirectedPolymer.Internal.WeightedCollisionSummability.Proofs.referenceWalkCollisionProbability_rpow_summable_iff_of_memLp

end
end DirectedPolymer.Internal.WeightedCollisionSummability.Providers
