-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.RandomEnvironment.NormalizedPointToPlanePartitionFunctionLowerLimit
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import DirectedPolymer.RandomEnvironment.MartingaleLimitProviders.AlmostSureConvergence

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer
public section

theorem normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hMeas : ∀ j, Measurable (ω j))
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d),
  Measurable (fun η : Ω => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x) ∧
  Integrable (fun η : Ω => (normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x).toReal) P ∧
  (∫⁻ η, normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x ∂P) ≤ 1 ∧
  ∀ᵐ η ∂P,
    normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x ≠ ∞ ∧
    Tendsto (fun n : ℕ => normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x)
      atTop (𝓝 (normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x))
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
