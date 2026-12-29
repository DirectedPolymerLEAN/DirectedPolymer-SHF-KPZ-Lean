-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.DisorderPhases

import DirectedPolymer.TiltedBlocksAndDisorder.Providers.B1

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer
public section

theorem normalizedFreeEnergy_eq_zero_of_weakDisorder : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hIndep : iIndepFun ω P) (x : LatticeSite d),
  WeakDisorder p ν β hExp P ω x →
    normalizedFreeEnergy p ν β hExp hAbs = 0
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.TiltedBlocksAndDisorder.Providers.normalizedFreeEnergy_eq_zero_of_weakDisorder
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
