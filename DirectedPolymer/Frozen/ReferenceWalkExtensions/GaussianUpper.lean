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

import DirectedPolymer.ReferenceWalkExtensions.Providers.B

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
namespace DirectedPolymer
public section

theorem referenceWalkTransitionProbability_gaussian_upper : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)),
  ∃ C : ℝ, 0 < C ∧
    ∀ (c : ℝ≥0) (hc : 0 < c)
      (hSub : ∀ b : Fin d.val,
        HasSubgaussianMGF (fun z : LatticeSite d => (z b : ℝ)) c p.toMeasure)
      (m n : ℕ) (hmn : m < n) (x y : LatticeSite d),
      let t : ℝ := ((n - m : ℕ) : ℝ)
      let s := stepDistributionSupportAffineDimension p
      referenceWalkTransitionProbability p m n hmn.le x y ≤
        ENNReal.ofReal (C * Real.rpow t (-(s : ℝ) / 2) *
          Real.exp (-(‖y - x‖ ^ 2) / (4 * (c : ℝ) * t)))
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.ReferenceWalkExtensions.Providers.referenceWalkTransitionProbability_gaussian_upper
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
