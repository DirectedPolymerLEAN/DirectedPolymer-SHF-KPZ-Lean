/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE in the parent folder.
Adapted for DirectedPolymer on 14 December 2026 from Critical2DKPZ.EhrhardType.integrable_exp_mul_of_isEhrhardType.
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

theorem integrable_exp_mul_of_isEhrhardType : (
∀ {ν : Measure ℝ}, IsEhrhardType ν →
  ∀ {q : ℝ}, q ≤ 0 → Integrable (fun x => Real.exp (q * x)) ν
) := @Critical2DKPZ.EhrhardType.integrable_exp_mul_of_isEhrhardType

end
end DirectedPolymer.Internal.GaussianConvexity.Providers
