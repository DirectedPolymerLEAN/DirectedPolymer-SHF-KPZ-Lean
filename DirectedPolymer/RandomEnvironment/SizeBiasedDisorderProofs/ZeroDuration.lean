module

public import DirectedPolymer.RandomEnvironment.SizeBiasedDisorderProofs.FirstMoment
public import DirectedPolymer.RandomEnvironment.Proofs.PathNormalization
public import DirectedPolymer.Frozen.FiniteVolumeIdentities.PointToPlanePartitionFunctionZeroDuration

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer.Internal.SizeBiasedDisorder.Proofs
public section

theorem sizeBiasedDisorderMeasure_self : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (m : ℕ) (x : LatticeSite d),
  sizeBiasedDisorderMeasure p ν β hExp P ω m m (Nat.le_refl m) x = P
) := by
  intro d Ω instΩ p ν instν β hExp P ω m x
  unfold sizeBiasedDisorderMeasure
  simp only [DirectedPolymer.Internal.normalized_pointToPlane_eq,
    DirectedPolymer.pointToPlanePartitionFunction_zero_duration]
  exact withDensity_one

end
end DirectedPolymer.Internal.SizeBiasedDisorder.Proofs
