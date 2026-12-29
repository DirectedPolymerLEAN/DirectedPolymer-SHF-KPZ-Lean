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
import DirectedPolymer.FreeEnergy.Providers.LogIntegrability

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace DirectedPolymer
public section

theorem normalizedPointToPlanePartitionFunction_ae_pos_finite_and_integrable_log : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hIndep : iIndepFun ω P),
  (∀ᵐ η ∂P, ∀ (x : LatticeSite d) (n : ℕ),
    0 < (normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x) ∧
      (normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x) < ⊤) ∧
  ∀ (x : LatticeSite d) (n : ℕ),
    Integrable (fun η => Real.log ((normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x).toReal)) P
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.FreeEnergy.normalizedPointToPlanePartitionFunction_ae_pos_finite_and_integrable_log
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
