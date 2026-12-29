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
import DirectedPolymer.FreeEnergy.Providers.EndpointFractionalMomentCriterion

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace DirectedPolymer
public section

theorem normalized_free_energy_neg_of_endpoint_fractional_moment_sum_lt_one : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hIndep : iIndepFun ω P)
  (x : LatticeSite d) (N : ℕ+) (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1),
  let A : ℝ≥0∞ := normalizedPointToPointPartitionFunctionMomentSum
    p ν β hExp P ω hLaw x (N : ℕ) γ hγ
  A < 1 →
    ∃ F : ℝ,
      (∀ z : LatticeSite d,
        Tendsto (fun n : ℕ+ => normalizedFiniteFreeEnergy p ν β hExp hAbs P ω hLaw hIndep z n) atTop (nhds F)) ∧
      F ≤ Real.log A.toReal / (γ * (N : ℝ)) ∧ F < 0
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.FreeEnergy.normalized_free_energy_neg_of_endpoint_fractional_moment_sum_lt_one
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
