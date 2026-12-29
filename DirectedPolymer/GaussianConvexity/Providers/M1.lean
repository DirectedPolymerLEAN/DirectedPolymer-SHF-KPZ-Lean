/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE in the parent folder.
Adapted for DirectedPolymer on 14 December 2026 from Critical2DKPZ.GaussianConvexity.ehrhardType_moment_bounds.
Source f1c98dacb2a83737096bd976019dfa2c5986ee5a. Recover first exponential integrability from the normalization.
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
) := by
  intro ν h hn
  exact Critical2DKPZ.GaussianConvexity.ehrhardType_moment_bounds ν h
    (Integrable.of_integral_ne_zero (hn.trans_ne one_ne_zero)) hn

end
end DirectedPolymer.Internal.GaussianConvexity.Providers
