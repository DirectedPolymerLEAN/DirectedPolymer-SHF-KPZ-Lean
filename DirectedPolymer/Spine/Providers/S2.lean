module

public import DirectedPolymer.Spine.Proofs.SpineBase

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer.Internal.Spine.Providers
public section

theorem pathTiltedDisorderMeasure_spec : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
  (a : PathIncrements d (N - m)),
  let T := pathTiltedDisorderMeasure ν β hExp P ω m N hmN x a
  IsProbabilityMeasure T ∧ iIndepFun ω T ∧
    ∀ j, IdentDistrib (ω j) id T
      (if j ∈ spineSites m N hmN x a then ν.tilted (fun r => β * r) else ν)
) := by
  exact @DirectedPolymer.Internal.Spine.Proofs.pathTiltedDisorderMeasure_spec

end
end DirectedPolymer.Internal.Spine.Providers
