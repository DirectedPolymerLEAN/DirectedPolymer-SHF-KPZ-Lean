-- FROZEN_ANCHOR_PREFIX_BEGIN
module

import DirectedPolymer.FreeEnergy.LimitProviders.OriginalExpectedLimit

public import DirectedPolymer.FreeEnergy
public import DirectedPolymer.FreeEnergy.NormalizedFreeEnergy
public import Mathlib.Probability.Independence.InfinitePi

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
universe u v
namespace DirectedPolymer
public section
theorem original_expected_log_partition_function_tendsto : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (_hIndep : iIndepFun ω P),
  (∀ (x : LatticeSite d) (N : ℕ+),
    Integrable (fun η => Real.log ((pointToPlanePartitionFunction p
      (gibbsFactor β (fun j => ω j η)) 0 (N : ℕ)
      (Nat.zero_le (N : ℕ)) x).toReal)) P) ∧
  ∀ x : LatticeSite d,
    Tendsto
      (fun N : ℕ+ =>
        (∫ η, Real.log ((pointToPlanePartitionFunction p
          (gibbsFactor β (fun j => ω j η)) 0 (N : ℕ)
          (Nat.zero_le (N : ℕ)) x).toReal) ∂P) / (N : ℝ))
      atTop (nhds (normalizedFreeEnergy p ν β hExp hAbs + cgf id ν β))
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.FreeEnergyLimits.original_expected_log_partition_function_tendsto
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
