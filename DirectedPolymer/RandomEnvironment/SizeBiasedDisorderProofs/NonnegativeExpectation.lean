module

public import DirectedPolymer.RandomEnvironment.SizeBiasedDisorderProofs.FirstMoment

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer.Internal.SizeBiasedDisorder.Proofs
public section

theorem lintegral_sizeBiasedDisorderMeasure : (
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
  ∀ f : Ω → ℝ≥0∞, AEMeasurable f Ptilde →
    (∫⁻ η, f η ∂Ptilde) = ∫⁻ η, W η * f η ∂P
) := by
  intro d Ω instΩ p ν instν β hExp P instP ω hIndep hLaw m N hmN x
  have hW := partitionFunction_properties p ν β hExp P ω hIndep hLaw m N hmN x
  dsimp only
  intro f hf
  exact lintegral_withDensity_eq_lintegral_mul₀' hW.1 hf

end
end DirectedPolymer.Internal.SizeBiasedDisorder.Proofs
