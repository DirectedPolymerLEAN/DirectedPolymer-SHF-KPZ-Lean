-- FROZEN_ANCHOR_PREFIX_BEGIN
module

import DirectedPolymer.FreeEnergy.LimitProviders.AlmostSureL1Limit

public import DirectedPolymer.FreeEnergy
public import DirectedPolymer.FreeEnergy.NormalizedFreeEnergy
public import Mathlib.Probability.Independence.InfinitePi

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
universe u v
namespace DirectedPolymer
public section
theorem normalizedFreeEnergy_ae_L1_limit : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (_hIndep : iIndepFun ω P),
  (∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    Integrable (fun r : ℝ => Real.exp ((-δ * β) * r)) ν) →
  let F : ℝ := normalizedFreeEnergy p ν β hExp hAbs
  let H (x : LatticeSite d) (N : ℕ+) (η : Ω) : ℝ :=
    Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) 0 (N : ℕ) (Nat.zero_le (N : ℕ)) x).toReal) / (N : ℝ)
  (∀ᵐ η ∂P, ∀ x : LatticeSite d,
    Tendsto (fun N : ℕ+ => H x N η) atTop (nhds F)) ∧
  (∀ (x : LatticeSite d) (N : ℕ+),
    Integrable (fun η => |H x N η - F|) P) ∧
  (∀ x : LatticeSite d,
    Tendsto (fun N : ℕ+ => ∫ η, |H x N η - F| ∂P)
      atTop (nhds (0 : ℝ)))
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.FreeEnergyLimits.normalizedFreeEnergy_ae_L1_limit
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
