module

public import DirectedPolymer.RandomEnvironment.SizeBiasedDisorderProofs.FirstMoment

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer.Internal.SizeBiasedDisorder.Proofs
public section

theorem sizeBiasedDisorderMeasure_spec : (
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
  IsProbabilityMeasure Ptilde ∧
    ∀ A : Set Ω, MeasurableSet A →
      Ptilde A = (∫⁻ η in A, W η ∂P) ∧
      Ptilde A = ENNReal.ofReal (∫ η in A, (W η).toReal ∂P)
) := by
  intro d Ω instΩ p ν instν β hExp P instP ω hIndep hLaw m N hmN x
  have hW := partitionFunction_properties p ν β hExp P ω hIndep hLaw m N hmN x
  dsimp only
  refine ⟨probability_withDensity P _ hW.2.1, ?_⟩
  intro A hA
  refine ⟨withDensity_apply _ hA, ?_⟩
  change P.withDensity _ A = _
  rw [withDensity_apply _ hA, integral_toReal
    (hW.1.mono_measure Measure.restrict_le_self)
    (ae_mono Measure.restrict_le_self hW.2.2)]
  exact (ENNReal.ofReal_toReal (ne_of_lt (lt_of_le_of_lt
    (setLIntegral_le_lintegral A _) (by rw [hW.2.1]; exact ENNReal.one_lt_top)))).symm

end
end DirectedPolymer.Internal.SizeBiasedDisorder.Proofs
