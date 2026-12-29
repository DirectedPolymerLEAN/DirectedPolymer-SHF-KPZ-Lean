-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Multidimensional invariance principle. Approved 22 December 2026, A3. -/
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

import DirectedPolymer.Donsker.Providers.A3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u
namespace DirectedPolymer
@[expose] public section


theorem rescaledWalkPath_isTightMeasureSet : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (h₂ : ∀ i : Fin d.val, MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure),
  let c := fun i : Fin d.val => ∫ z : LatticeSite d, (z i : ℝ) ∂p.toMeasure
  IsTightMeasureSet (Set.range fun n => (referenceWalkIncrementLaw p).map
    (rescaledWalkPath c (fun j => Real.sqrt j) n))
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.Donsker.Providers.A3
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
