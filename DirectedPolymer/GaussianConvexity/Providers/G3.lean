/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE in the parent folder.
Adapted for DirectedPolymer on 14 December 2026 from Critical2DKPZ.EhrhardType.isEhrhardType_of_tendsto.
Source f1c98dacb2a83737096bd976019dfa2c5986ee5a. Expose the approved local name and binders.
-/
module

public import DirectedPolymer.GaussianConvexity.Critical2DKPZ.GaussianConvexity.ConvexGaussian
public import DirectedPolymer.GaussianConvexity.Critical2DKPZ.EhrhardType.WeakClosure
public import DirectedPolymer.GaussianConvexity.Critical2DKPZ.GaussianConvexity.EhrhardMomentBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open Critical2DKPZ (IsEhrhardType logMGFRatio)
namespace DirectedPolymer.Internal.GaussianConvexity.Providers
public section

theorem isEhrhardType_of_tendsto : (
∀ (ν : ℕ → ProbabilityMeasure ℝ) (νlim : ProbabilityMeasure ℝ),
  Tendsto ν atTop (nhds νlim) →
  (∀ n, IsEhrhardType (ν n : Measure ℝ)) →
  IsEhrhardType (νlim : Measure ℝ)
) := @Critical2DKPZ.EhrhardType.isEhrhardType_of_tendsto

end
end DirectedPolymer.Internal.GaussianConvexity.Providers
