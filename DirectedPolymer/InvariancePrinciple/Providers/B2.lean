module

public import DirectedPolymer.InvariancePrinciple.Providers.Support.ResultB2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.InvariancePrinciple.Providers
@[expose] public section

theorem B2 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x),
  let w := fun η j => (normalizedGibbsFactor ν β hExp (fun l => ω l η) j).val
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ (N : ℕ)
    (F : (ℕ → LatticeSite d) → ℝ) (hF : Measurable F)
    (hb : ∀ b, F b ∈ Set.Icc (0 : ℝ) 1)
    (hAfter : ∀ b b', (∀ i, m ≤ i → b i = b' i) → F b = F b'),
    Integrable (fun η => polymerExpectation p (w η) x N F) P ∧
    (∫ η, |polymerExpectation p (w η) x N F -
      (∫ b, F b ∂referenceWalkIncrementLaw p)| ∂P) < ε
) := @DirectedPolymer.Internal.InvariancePrinciple.Proofs.B2

end
end DirectedPolymer.Internal.InvariancePrinciple.Providers
