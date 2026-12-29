module

public import DirectedPolymer.Donsker.Providers.Support.ResultC3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology ProbabilityTheory
universe u
namespace DirectedPolymer.Internal.Donsker.Providers
@[expose] public section

theorem C3 : (
∀ {d : ℕ+}
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder (simpleSymmetricStepDistribution d) ν β hExp P ω x),
  let p := simpleSymmetricStepDistribution d
  let w := fun η j => (normalizedGibbsFactor ν β hExp (fun l => ω l η) j).val
  ∀ (μ : ProbabilityMeasure C(Set.Icc (0 : ℝ) 1, Fin d.val → ℝ))
    (hμ : IsBrownianMotionLaw ((d.val : ℝ)⁻¹ • (1 : Matrix (Fin d.val) (Fin d.val) ℝ)) μ)
    (f : (C(Set.Icc (0 : ℝ) 1, Fin (d : ℕ) → ℝ)) →ᵇ ℝ),
    let Y := fun n N η => polymerExpectation p (w η) x N (fun b => f (rescaledWalkPath 0 (fun j => Real.sqrt j) n b))
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n ≤ N →
      Integrable (Y n N) P ∧ (∫ η, |Y n N η - (∫ y, f y ∂(μ : Measure _))| ∂P) < ε) ∧
    TendstoInMeasure P (fun n => Y n n) atTop (fun _ => ∫ y, f y ∂(μ : Measure _))
) := @DirectedPolymer.Internal.Donsker.Proofs.C3

end
end DirectedPolymer.Internal.Donsker.Providers
