module

public import DirectedPolymer.RandomEnvironment.MartingaleLimitProofs.Convergence

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal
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
) := by
  exact MartingaleLimits.normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit

end
end DirectedPolymer.Internal
