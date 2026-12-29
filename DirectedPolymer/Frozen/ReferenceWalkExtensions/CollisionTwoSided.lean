-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.Foundations.PathPosition
public import DirectedPolymer.ReferenceWalk.StepDistributionSupportAffineDimension
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.Moments.SubGaussian

import DirectedPolymer.ReferenceWalkExtensions.Providers.A

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
namespace DirectedPolymer
public section

theorem referenceWalkCollisionProbability_two_sided_of_memLp : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (hL2 : ∀ b : Fin d.val,
    MemLp (fun z : LatticeSite d => (z b : ℝ)) 2 p.toMeasure),
  let s := stepDistributionSupportAffineDimension p
  let M := ∫ z, ∑ b : Fin d.val, (z b : ℝ) ^ 2 ∂p.toMeasure
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ+,
    let a := Real.rpow (n : ℝ) (-(s : ℝ) / 2)
    let q := referenceWalkCollisionProbability p (n : ℕ)
    ENNReal.ofReal ((9 / (16 * (4 * Real.sqrt M + 1) ^ s)) * a) ≤ q ∧
      q ≤ ENNReal.ofReal (C * a)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.ReferenceWalkExtensions.Providers.referenceWalkCollisionProbability_two_sided_of_memLp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
