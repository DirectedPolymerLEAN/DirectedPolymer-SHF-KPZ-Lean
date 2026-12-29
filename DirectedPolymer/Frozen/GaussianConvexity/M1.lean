-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Adapted from Scott Armstrong, Critical2DKPZ (2026), Apache-2.0. See LICENSE.
DirectedPolymer, 14 December 2026. Approved local interface M1. -/
module

public import DirectedPolymer.GaussianConvexity.Critical2DKPZ.GaussianConvexity.ConvexGaussian
public import DirectedPolymer.GaussianConvexity.Critical2DKPZ.EhrhardType.WeakClosure
public import DirectedPolymer.GaussianConvexity.Critical2DKPZ.GaussianConvexity.EhrhardMomentBounds

import DirectedPolymer.GaussianConvexity.Providers.M1

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open Critical2DKPZ (IsEhrhardType logMGFRatio)
namespace DirectedPolymer
public section

theorem isEhrhardType_normalized_moment_bounds : (
∀ (ν : Measure ℝ), IsEhrhardType ν →
  (∫ x, Real.exp x ∂ν) = 1 →
  Integrable (fun x => x ^ 2) ν ∧
  Var[id; ν] ≤ -2 * (∫ x, x ∂ν) ∧
  (∀ q : ℝ, 0 ≤ q → Real.log (∫ x, Real.exp (-q * x) ∂ν) ≤
    -q * (∫ x, x ∂ν) + q ^ 2 / 2 * Var[id; ν]) ∧
  (Integrable (fun x => Real.exp (2 * x)) ν →
    -(∫ x, x ∂ν) ≤ Real.log (∫ x, Real.exp (2 * x) ∂ν) / 2 ∧
    ∀ q : ℝ, 0 ≤ q → (∫ x, Real.exp (-q * x) ∂ν) ≤
      (∫ x, Real.exp (2 * x) ∂ν) ^ (q * (q + 1) / 2))
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.GaussianConvexity.Providers.isEhrhardType_normalized_moment_bounds
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
