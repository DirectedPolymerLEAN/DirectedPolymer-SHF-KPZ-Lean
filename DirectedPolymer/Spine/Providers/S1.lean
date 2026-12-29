module

public import DirectedPolymer.Spine.Proofs.SpineBase

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer.Internal.Spine.Providers
public section

theorem sizeBiasedPathDisorderMeasure_apply_singleton_prod : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
  (a : PathIncrements d (N - m)) (E : Set Ω) (hE : MeasurableSet E),
  sizeBiasedPathDisorderMeasure p ν β hExp P ω m N hmN x ({a} ×ˢ E) =
    referencePathProbability p a *
      pathTiltedDisorderMeasure ν β hExp P ω m N hmN x a E
) := by
  exact @DirectedPolymer.Internal.Spine.Proofs.sizeBiasedPathDisorderMeasure_apply_singleton_prod

end
end DirectedPolymer.Internal.Spine.Providers
