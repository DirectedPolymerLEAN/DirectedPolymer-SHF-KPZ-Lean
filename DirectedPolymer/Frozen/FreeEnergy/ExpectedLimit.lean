-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.RandomEnvironment
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Order.Filter.AtTopBot.Basic

public import DirectedPolymer.FreeEnergy.NormalizedFiniteFreeEnergy
public import DirectedPolymer.FreeEnergy.NormalizedPointToPointPartitionFunctionMomentSum
import DirectedPolymer.FreeEnergy.Providers.ExpectedLimit

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace DirectedPolymer
public section

theorem exists_unique_normalized_free_energy_limit : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hIndep : iIndepFun ω P),
  ∃! F : ℝ,
    (∀ x : LatticeSite d,
      Tendsto (fun N : ℕ+ => normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep x N)
        atTop (nhds F)) ∧
    (∀ (x : LatticeSite d) (N : ℕ+), normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep x N ≤ F) ∧
    β * (∫ r : ℝ, r ∂ν) - cgf id ν β ≤ F ∧ F ≤ 0
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.FreeEnergy.exists_unique_normalized_free_energy_limit
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
