module

public import DirectedPolymer.RandomEnvironment.SizeBiasedPathDisorderProofs.ProbabilityAndPathMarginal

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer.Internal.SizeBiasedPathDisorder
public section

theorem sizeBiasedPathDisorderMeasure_spec : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d),
  let J : Measure (PathIncrements d (N - m) × Ω) :=
    sizeBiasedPathDisorderMeasure p ν β hExp P ω m N hmN x
  IsProbabilityMeasure J ∧
    Measure.map Prod.fst J =
      Measure.pi (fun _ : Fin (N - m) => p.toMeasure)
) := by
  exact @DirectedPolymer.Internal.SizeBiasedPathDisorder.Proofs.sizeBiasedPathDisorderMeasure_spec

end
end DirectedPolymer.Internal.SizeBiasedPathDisorder
