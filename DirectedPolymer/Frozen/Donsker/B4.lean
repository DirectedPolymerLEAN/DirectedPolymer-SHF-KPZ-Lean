-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Multidimensional invariance principle. Approved 22 December 2026, B4. -/
module

public import DirectedPolymer.InvariancePrinciple
public import DirectedPolymer.Frozen.WalkBounds.SimpleSymmetricMoments
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.Moments.Covariance

public import DirectedPolymer.Donsker.ReferenceWalkCovariance
public import DirectedPolymer.Donsker.IsBrownianMotionLaw

import DirectedPolymer.Donsker.Providers.B4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u
namespace DirectedPolymer
@[expose] public section


theorem simpleSymmetric_rescaledWalkPath_tendstoInDistribution : (
∀ d : ℕ+,
  let p := simpleSymmetricStepDistribution d
  let covMatrix := ((d.val : ℝ)⁻¹ • (1 : Matrix (Fin d.val) (Fin d.val) ℝ))
  letI : IsProbabilityMeasure (referenceWalkIncrementLaw p) := by
    unfold referenceWalkIncrementLaw
    infer_instance
  ∃ μ : ProbabilityMeasure C(Set.Icc (0 : ℝ) 1, Fin d.val → ℝ),
    IsBrownianMotionLaw covMatrix μ ∧
    (∀ ρ, IsBrownianMotionLaw covMatrix ρ → ρ = μ) ∧
    TendstoInDistribution (rescaledWalkPath 0 (fun j => Real.sqrt j))
      atTop id (fun _ => referenceWalkIncrementLaw p) (μ : Measure _)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.Donsker.Providers.B4
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
