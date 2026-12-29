-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Adapted from Scott Armstrong, Critical2DKPZ (2026), Apache-2.0. See LICENSE.
DirectedPolymer, 14 December 2026. Approved local interface G3. -/
module

public import DirectedPolymer.GaussianConvexity.Critical2DKPZ.GaussianConvexity.ConvexGaussian
public import DirectedPolymer.GaussianConvexity.Critical2DKPZ.EhrhardType.WeakClosure
public import DirectedPolymer.GaussianConvexity.Critical2DKPZ.GaussianConvexity.EhrhardMomentBounds

import DirectedPolymer.GaussianConvexity.Providers.G3

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open Critical2DKPZ (IsEhrhardType logMGFRatio)
namespace DirectedPolymer
public section

theorem isEhrhardType_of_tendsto : (
∀ (ν : ℕ → ProbabilityMeasure ℝ) (νlim : ProbabilityMeasure ℝ),
  Tendsto ν atTop (nhds νlim) →
  (∀ n, IsEhrhardType (ν n : Measure ℝ)) →
  IsEhrhardType (νlim : Measure ℝ)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.GaussianConvexity.Providers.isEhrhardType_of_tendsto
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
