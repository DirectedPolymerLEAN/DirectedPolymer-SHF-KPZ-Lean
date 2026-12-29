module

public import DirectedPolymer.TiltedBlocksAndDisorder.Proofs.Phases

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ENNReal
universe u
namespace DirectedPolymer.Internal.TiltedBlocksAndDisorder.Providers
public section

theorem normalizedFreeEnergy_eq_zero_of_weakDisorder : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (hIndep : iIndepFun ω P) (x : LatticeSite d),
  WeakDisorder p ν β hExp P ω x →
    normalizedFreeEnergy p ν β hExp hAbs = 0
) := by
  exact @DirectedPolymer.Internal.TiltedBlocksAndDisorder.Proofs.normalizedFreeEnergy_eq_zero_of_weakDisorder

end
end DirectedPolymer.Internal.TiltedBlocksAndDisorder.Providers
