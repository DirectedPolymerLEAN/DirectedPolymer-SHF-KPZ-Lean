module

public import DirectedPolymer.RandomEnvironment.SizeBiasedPathDisorderProofs.DisorderMarginal

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer.Internal.SizeBiasedPathDisorder
public section

theorem sizeBiasedPathDisorderMeasure_map_snd : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
  (hMeas : ∀ j, m < j.1.val → j.1.val ≤ N → AEMeasurable (ω j) P),
  Measure.map Prod.snd (sizeBiasedPathDisorderMeasure p ν β hExp P ω m N hmN x) =
    sizeBiasedDisorderMeasure p ν β hExp P ω m N hmN x
) := by
  exact @DirectedPolymer.Internal.SizeBiasedPathDisorder.Proofs.sizeBiasedPathDisorderMeasure_map_snd

end
end DirectedPolymer.Internal.SizeBiasedPathDisorder
