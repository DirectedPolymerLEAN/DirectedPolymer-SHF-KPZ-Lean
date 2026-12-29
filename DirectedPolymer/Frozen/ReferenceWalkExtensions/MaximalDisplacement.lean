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

import DirectedPolymer.ReferenceWalkExtensions.Providers.C

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal NNReal
namespace DirectedPolymer
public section

theorem referenceWalk_maximal_displacement_le_of_subgaussian : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (c : ℝ≥0) (hc : 0 < c)
  (hSub : ∀ b : Fin d.val,
    HasSubgaussianMGF (fun z : LatticeSite d => (z b : ℝ)) c p.toMeasure)
  (m n : ℕ) (x : LatticeSite d) (i j : Set.Icc m n) (hij : i.val < j.val)
  (r : ℝ) (hr : 0 ≤ r),
  let μ := Measure.pi (fun _ : Fin (n - m) => p.toMeasure)
  μ.real {a | ∃ k : Set.Icc m n, i.val ≤ k.val ∧ k.val ≤ j.val ∧
    r ≤ ‖pathPosition m n x a k - pathPosition m n x a i‖} ≤
    2 * (d.val : ℝ) *
      Real.exp (-(r ^ 2) / (2 * (c : ℝ) * ((j.val - i.val : ℕ) : ℝ)))
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.ReferenceWalkExtensions.Providers.referenceWalk_maximal_displacement_le_of_subgaussian
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
