-- FROZEN_ANCHOR_PREFIX_BEGIN
module

import DirectedPolymer.FreeEnergy.LimitProviders.Characterization

public import DirectedPolymer.FreeEnergy
public import DirectedPolymer.FreeEnergy.NormalizedFreeEnergy
public import Mathlib.Probability.Independence.InfinitePi

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
universe u v
namespace DirectedPolymer
public section
theorem normalizedFreeEnergy_characterization : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hIndep : iIndepFun ω P),
  let F : ℝ := normalizedFreeEnergy p ν β hExp hAbs
  (∀ x : LatticeSite d,
    Tendsto (fun N : ℕ+ => normalizedFiniteFreeEnergy p ν β hExp hAbs
      P ω hLaw hIndep x N) atTop (nhds F)) ∧
  (∀ (x : LatticeSite d) (N : ℕ+),
    normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep x N ≤ F) ∧
  β * (∫ r : ℝ, r ∂ν) - cgf id ν β ≤ F ∧ F ≤ 0 ∧
  ∀ G : ℝ,
    (∀ x : LatticeSite d,
      Tendsto (fun N : ℕ+ => normalizedFiniteFreeEnergy p ν β hExp hAbs
        P ω hLaw hIndep x N) atTop (nhds G)) → G = F
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.FreeEnergyLimits.normalizedFreeEnergy_characterization
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
