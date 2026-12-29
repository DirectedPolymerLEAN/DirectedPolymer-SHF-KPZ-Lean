-- FROZEN_ANCHOR_PREFIX_BEGIN
module

import DirectedPolymer.FreeEnergy.LimitProviders.RealizationInvariance

public import DirectedPolymer.FreeEnergy
public import DirectedPolymer.FreeEnergy.NormalizedFreeEnergy
public import Mathlib.Probability.Independence.InfinitePi

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
universe u v
namespace DirectedPolymer
public section
theorem normalizedFiniteFreeEnergy_eq_of_iid_laws : (
∀ {d : ℕ+} {Ω : Type u} {Ξ : Type v}
  [MeasurableSpace Ω] [MeasurableSpace Ξ]
  (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (hIndep : iIndepFun ω P)
  (Q : Measure Ξ) [IsProbabilityMeasure Q]
  (ξ : (ℕ+ × LatticeSite d) → Ξ → ℝ)
  (hLaw' : ∀ j, IdentDistrib (ξ j) id Q ν) (hIndep' : iIndepFun ξ Q)
  (x y : LatticeSite d) (N : ℕ+),
  normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep x N =
    normalizedFiniteFreeEnergy p ν β hExp hAbs Q ξ hLaw' hIndep' y N
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.FreeEnergyLimits.normalizedFiniteFreeEnergy_eq_of_iid_laws
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
