module

public import DirectedPolymer.L2AndConcentration.Proofs.Polymer

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.L2AndConcentration.Providers
public section

theorem normalizedPointToPlanePartitionFunction_tendsto_L2_of_variance_mul_green_lt_one : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hSmall : normalizedDisorderWeightVariance ν β hExp *
    referenceWalkCollisionGreenFunction p < 1)
  (m : ℕ) (x : LatticeSite d),
  let W : ℕ → Ω → ℝ≥0∞ := fun k η =>
    normalizedPointToPlanePartitionFunction p ν β hExp
      (fun j => ω j η) m (m + k) (Nat.le_add_right m k) x
  let Wlim : Ω → ℝ≥0∞ := fun η =>
    normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp
      (environmentShift m 0 (fun j => ω j η)) x
  let M : ℕ → ℝ≥0∞ := fun k => ∫⁻ η, (W k η) ^ 2 ∂P
  (⨆ k : ℕ, M k) ≤ (1 - normalizedDisorderWeightVariance ν β hExp *
    referenceWalkCollisionGreenFunction p)⁻¹ ∧
  (∀ k : ℕ, MemLp (fun η => (W k η).toReal) 2 P) ∧
  MemLp (fun η => (Wlim η).toReal) 2 P ∧
  Tendsto (fun k : ℕ => eLpNorm
    (fun η => (W k η).toReal - (Wlim η).toReal) 2 P) atTop (𝓝 0)
) := by
  exact @polymer_collision_bound
end
end DirectedPolymer.Internal.L2AndConcentration.Providers
