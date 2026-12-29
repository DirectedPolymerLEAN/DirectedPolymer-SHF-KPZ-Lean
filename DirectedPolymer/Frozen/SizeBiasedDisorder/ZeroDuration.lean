-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.RandomEnvironment.SizeBiasedDisorderMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import DirectedPolymer.RandomEnvironment.SizeBiasedDisorderProviders.ZeroDuration

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer
set_option linter.unusedVariables false
public section

theorem sizeBiasedDisorderMeasure_self : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (m : ℕ) (x : LatticeSite d),
  sizeBiasedDisorderMeasure p ν β hExp P ω m m (Nat.le_refl m) x = P
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.SizeBiasedDisorder.sizeBiasedDisorderMeasure_self
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
