-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Multidimensional invariance principle. Approved 22 December 2026, A2. -/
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

import DirectedPolymer.Donsker.Providers.A2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u
namespace DirectedPolymer
@[expose] public section


theorem rescaledWalkPath_finiteDimensional_tendsto : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (h₂ : ∀ i : Fin d.val, MemLp (fun z : LatticeSite d => (z i : ℝ)) 2 p.toMeasure)
  (k : ℕ) (t : Fin k → Set.Icc (0 : ℝ) 1),
  let c := fun i : Fin d.val => ∫ z : LatticeSite d, (z i : ℝ) ∂p.toMeasure
  let K : Matrix (Fin k × Fin d.val) (Fin k × Fin d.val) ℝ :=
    Matrix.of fun a b => min (t a.1).val (t b.1).val *
      referenceWalkCovariance p h₂ a.2 b.2
  letI : IsProbabilityMeasure (referenceWalkIncrementLaw p) := by
    unfold referenceWalkIncrementLaw
    infer_instance
  K.PosSemidef ∧
    TendstoInDistribution
      (fun n b => WithLp.toLp 2 (fun a : Fin k × Fin d.val =>
        rescaledWalkPath c (fun j => Real.sqrt j) n b (t a.1) a.2))
      atTop id (fun _ => referenceWalkIncrementLaw p) (multivariateGaussian 0 K)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.Donsker.Providers.A2
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
