module

public import DirectedPolymer.RandomEnvironment.SizeBiasedDisorderProofs.FractionalMomentPolymer

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer.Internal.SizeBiasedDisorder
public section

theorem integral_rpow_normalizedPointToPlanePartitionFunction_le_of_sizeBiasedDisorderMeasure_event : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d),
  let Ptilde : Measure Ω := sizeBiasedDisorderMeasure p ν β hExp P ω m N hmN x
  let W : Ω → ℝ≥0∞ := fun η => normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j η) m N hmN x
  ∀ (θ : ℝ), 0 < θ → θ < 1 →
    ∀ A : Set Ω, MeasurableSet A →
      Integrable (fun η => Real.rpow (W η).toReal θ) P ∧
      (∫ η, Real.rpow (W η).toReal θ ∂P) ≤
        Real.rpow (P A).toReal (1 - θ) + Real.rpow (Ptilde Aᶜ).toReal θ
) := by
  exact @DirectedPolymer.Internal.SizeBiasedDisorder.Proofs.integral_rpow_normalizedPointToPlanePartitionFunction_le_of_sizeBiasedDisorderMeasure_event

end
end DirectedPolymer.Internal.SizeBiasedDisorder
