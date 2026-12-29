-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.ReferenceWalk.Estimates
public import DirectedPolymer.ReferenceWalkExtensions

import DirectedPolymer.WeightedCollisionSummability.Providers.Criterion

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
namespace DirectedPolymer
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
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.WeightedCollisionSummability.Providers.referenceWalkCollisionProbability_rpow_summable_iff_of_memLp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
