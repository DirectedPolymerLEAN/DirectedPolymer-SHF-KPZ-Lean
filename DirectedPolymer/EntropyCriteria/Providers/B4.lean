module

public import DirectedPolymer.EntropyCriteria.Providers.Support.ResultB4

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.EntropyCriteria.Providers
@[expose] public section

theorem B4 : (
∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω]
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (_hIndep : iIndepFun ω P) (_hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d)
  (_hEntropy : referenceWalkIncrementEntropy p <
    InformationTheory.klDiv (ν.tilted (fun r => β * r)) ν),
  StrongDisorder p ν β hExp P ω x
) := @DirectedPolymer.Internal.EntropyCriteria.Proofs.B4

end
end DirectedPolymer.Internal.EntropyCriteria.Providers
