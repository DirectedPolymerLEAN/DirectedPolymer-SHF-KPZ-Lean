module

public import DirectedPolymer.Spine.Proofs.Spine

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer.Internal.Spine.Providers
public section

theorem sizeBiasedPathDisorderMeasure_spine_representation : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d),
  let Q := (Measure.pi (fun _ : Fin (N - m) => p.toMeasure)).prod
    (P.prod (Measure.infinitePi (fun _ : ℕ+ => ν.tilted (fun r => β * r))))
  let Y := fun z : PathIncrements d (N - m) × Ω × (ℕ+ → ℝ) =>
    spineEnvironment m N hmN x z.1 (fun j => ω j z.2.1) z.2.2
  Measure.map (fun z => (z.1, Y z)) Q =
    Measure.map (fun z => (z.1, fun j => ω j z.2))
      (sizeBiasedPathDisorderMeasure p ν β hExp P ω m N hmN x)
) := by
  exact @DirectedPolymer.Internal.Spine.Proofs.sizeBiasedPathDisorderMeasure_spine_representation

end
end DirectedPolymer.Internal.Spine.Providers
