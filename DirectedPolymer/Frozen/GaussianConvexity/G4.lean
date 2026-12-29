-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Adapted from Scott Armstrong, Critical2DKPZ (2026), Apache-2.0. See LICENSE.
DirectedPolymer, 14 December 2026. Approved local interface G4. -/
module

public import DirectedPolymer.GaussianConvexity.Critical2DKPZ.GaussianConvexity.ConvexGaussian
public import DirectedPolymer.GaussianConvexity.Critical2DKPZ.EhrhardType.WeakClosure
public import DirectedPolymer.GaussianConvexity.Critical2DKPZ.GaussianConvexity.EhrhardMomentBounds

import DirectedPolymer.GaussianConvexity.Providers.G4

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open Critical2DKPZ (IsEhrhardType logMGFRatio)
namespace DirectedPolymer
public section

theorem integrable_exp_mul_of_isEhrhardType : (
∀ {ν : Measure ℝ}, IsEhrhardType ν →
  ∀ {q : ℝ}, q ≤ 0 → Integrable (fun x => Real.exp (q * x)) ν
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.GaussianConvexity.Providers.integrable_exp_mul_of_isEhrhardType
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
