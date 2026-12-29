-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.RandomEnvironment.NormalizedPointToPlanePartitionFunctionLowerLimit
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import DirectedPolymer.RandomEnvironment.MartingaleLimitProviders.StrongDisorderConsequences

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer
public section

theorem normalizedPointToPlanePartitionFunction_strong_disorder_consequences : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hMeas : ∀ j, Measurable (ω j))
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d)
  (hStrong : ∀ᵐ η ∂P, Tendsto (fun n : ℕ => normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x)
    atTop (𝓝 (0 : ℝ≥0∞))),
  (¬ UniformIntegrable (fun n : ℕ => fun η : Ω => (normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x).toReal) 1 P) ∧
  (∫⁻ η, ⨆ n : ℕ, normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x ∂P) = ∞ ∧
  ∀ (θ : ℝ), 0 < θ → θ < 1 →
    Tendsto (fun n : ℕ => ∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x) ^ θ ∂P) atTop (𝓝 0)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.normalizedPointToPlanePartitionFunction_strong_disorder_consequences
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
