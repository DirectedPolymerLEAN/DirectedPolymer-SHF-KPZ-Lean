module

public import DirectedPolymer.RandomEnvironment.SizeBiasedDisorderProofs.ZeroDuration

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer.Internal.SizeBiasedDisorder
public section

theorem sizeBiasedDisorderMeasure_self : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (m : ℕ) (x : LatticeSite d),
  sizeBiasedDisorderMeasure p ν β hExp P ω m m (Nat.le_refl m) x = P
) := by
  exact @DirectedPolymer.Internal.SizeBiasedDisorder.Proofs.sizeBiasedDisorderMeasure_self

end
end DirectedPolymer.Internal.SizeBiasedDisorder
