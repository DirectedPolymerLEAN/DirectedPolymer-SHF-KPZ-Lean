/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE in the parent folder.
Adapted for DirectedPolymer on 14 December 2026 from Critical2DKPZ.EhrhardType.isEhrhardType_iff_exists_monotone_convex.
Source f1c98dacb2a83737096bd976019dfa2c5986ee5a. Apply each direction directly to avoid a redundant probability premise.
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

theorem isEhrhardType_iff_exists_monotone_convex : (
∀ (ν : Measure ℝ), IsEhrhardType ν ↔
  ∃ h : ℝ → ℝ, Monotone h ∧ ConvexOn ℝ Set.univ h ∧
    ν = (gaussianReal 0 1).map h
) := by
  intro ν
  constructor
  · exact Critical2DKPZ.EhrhardType.exists_monotone_convex_representative
  · rintro ⟨h, hh, hc, rfl⟩
    exact Critical2DKPZ.EhrhardType.isEhrhardType_map_of_monotone_convex hh hc

end
end DirectedPolymer.Internal.GaussianConvexity.Providers
