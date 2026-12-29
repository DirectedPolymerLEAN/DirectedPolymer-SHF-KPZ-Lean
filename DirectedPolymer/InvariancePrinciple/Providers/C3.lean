module

public import DirectedPolymer.InvariancePrinciple.Providers.Support.ResultC3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.InvariancePrinciple.Providers
@[expose] public section

theorem C3 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x),
  let w := fun η j => (normalizedGibbsFactor ν β hExp (fun l => ω l η) j).val
  ∀ (c : Fin (d : ℕ) → ℝ) (scale : ℕ → ℝ) (hScale : Tendsto scale atTop atTop)
    (μ : Measure (C(Set.Icc (0 : ℝ) 1, Fin (d : ℕ) → ℝ))) [IsProbabilityMeasure μ]
    (hLimit : ∀ f : (C(Set.Icc (0 : ℝ) 1, Fin (d : ℕ) → ℝ)) →ᵇ ℝ,
      Tendsto (fun n => ∫ b, f (rescaledWalkPath c scale n b) ∂referenceWalkIncrementLaw p)
        atTop (𝓝 (∫ y, f y ∂μ)))
    (f : (C(Set.Icc (0 : ℝ) 1, Fin (d : ℕ) → ℝ)) →ᵇ ℝ),
    let Y := fun n N η => polymerExpectation p (w η) x N (fun b => f (rescaledWalkPath c scale n b))
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n ≤ N →
      Integrable (Y n N) P ∧ (∫ η, |Y n N η - (∫ y, f y ∂μ)| ∂P) < ε) ∧
    TendstoInMeasure P (fun n => Y n n) atTop (fun _ => ∫ y, f y ∂μ)
) := @DirectedPolymer.Internal.InvariancePrinciple.Proofs.C3

end
end DirectedPolymer.Internal.InvariancePrinciple.Providers
