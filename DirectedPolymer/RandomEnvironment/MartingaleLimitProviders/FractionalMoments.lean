module

public import DirectedPolymer.RandomEnvironment.MartingaleLimitProofs.FractionalMoments

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
namespace DirectedPolymer.Internal
public section

theorem normalizedPointToPlanePartitionFunction_fractional_moments_tendsto : (
∀ {d : ℕ+} {Ω : Type*} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hMeas : ∀ j, Measurable (ω j))
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1),
  UniformIntegrable (fun n : ℕ => fun η : Ω => ((normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x).toReal) ^ θ) 1 P ∧
  (∀ n : ℕ, (∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x) ^ θ ∂P) < ∞) ∧
  (∫⁻ η, (normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x) ^ θ ∂P) < ∞ ∧
  Tendsto (fun n : ℕ => ∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) 0 n (Nat.zero_le n) x) ^ θ ∂P) atTop
    (𝓝 (∫⁻ η, (normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => ω j η) x) ^ θ ∂P))
) := by
  exact MartingaleLimits.normalizedPointToPlanePartitionFunction_fractional_moments_tendsto

end
end DirectedPolymer.Internal
