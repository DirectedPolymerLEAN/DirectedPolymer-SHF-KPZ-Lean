-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Adapted from Scott Armstrong, Critical2DKPZ (2026), Apache-2.0. See LICENSE.
DirectedPolymer, 14 December 2026. Approved local interface G1. -/
module

public import DirectedPolymer.GaussianConvexity.Critical2DKPZ.GaussianConvexity.ConvexGaussian
public import DirectedPolymer.GaussianConvexity.Critical2DKPZ.EhrhardType.WeakClosure
public import DirectedPolymer.GaussianConvexity.Critical2DKPZ.GaussianConvexity.EhrhardMomentBounds

import DirectedPolymer.GaussianConvexity.Providers.G1

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open Critical2DKPZ (IsEhrhardType logMGFRatio)
namespace DirectedPolymer
public section

theorem isEhrhardType_map_of_convex_gaussian : (
∀ {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsGaussian μ]
  (F : EuclideanSpace ℝ (Fin d) → ℝ), ConvexOn ℝ Set.univ F →
  IsEhrhardType (μ.map F)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.GaussianConvexity.Providers.isEhrhardType_map_of_convex_gaussian
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
