module

public import DirectedPolymer.InvariancePrinciple.Providers.Support.ResultB3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.InvariancePrinciple.Providers
@[expose] public section

theorem B3 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x),
  let w := fun η j => (normalizedGibbsFactor ν β hExp (fun l => ω l η) j).val
  let R := referenceWalkIncrementLaw p
  ∀ (F : ℕ → (ℕ → LatticeSite d) → ℝ) (hF : ∀ n, Measurable (F n))
    (hBound : ∃ C : ℝ, ∀ n b, |F n b| ≤ C)
    (hReplace : ∀ m : ℕ, Tendsto (fun n =>
      ∫ z, |F n z.1 - F n (fun i => if i < m then z.2 i else z.1 i)| ∂(R.prod R)) atTop (𝓝 0)),
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n ≤ N →
      Integrable (fun η => polymerExpectation p (w η) x N (F n)) P ∧
      (∫ η, |polymerExpectation p (w η) x N (F n) - (∫ b, F n b ∂R)| ∂P) < ε
) := @DirectedPolymer.Internal.InvariancePrinciple.Proofs.B3

end
end DirectedPolymer.Internal.InvariancePrinciple.Providers
