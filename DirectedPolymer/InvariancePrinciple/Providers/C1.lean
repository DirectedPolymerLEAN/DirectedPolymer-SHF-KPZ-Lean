module

public import DirectedPolymer.InvariancePrinciple.Providers.Support.ResultC1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.InvariancePrinciple.Providers
@[expose] public section

theorem C1 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (hWeak : WeakDisorder p ν β hExp P ω x),
  let w := fun η j => (normalizedGibbsFactor ν β hExp (fun l => ω l η) j).val
  let R := referenceWalkIncrementLaw p
  ∀ {E : Type v} [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (X : ℕ → (ℕ → LatticeSite d) → E) (hX : ∀ n, Measurable (X n))
    (hLimit : ∀ f : E →ᵇ ℝ, Tendsto (fun n => ∫ b, f (X n b) ∂R)
      atTop (𝓝 (∫ y, f y ∂μ)))
    (hReplace : ∀ m : ℕ, TendstoInMeasure (R.prod R)
      (fun n z => dist (X n z.1) (X n (fun i => if i < m then z.2 i else z.1 i))) atTop (fun _ => 0))
    (f : E →ᵇ ℝ),
    let Y := fun n N η => polymerExpectation p (w η) x N (fun b => f (X n b))
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n ≤ N →
      Integrable (Y n N) P ∧ (∫ η, |Y n N η - (∫ y, f y ∂μ)| ∂P) < ε) ∧
    TendstoInMeasure P (fun n => Y n n) atTop (fun _ => ∫ y, f y ∂μ)
) := @DirectedPolymer.Internal.InvariancePrinciple.Proofs.C1

end
end DirectedPolymer.Internal.InvariancePrinciple.Providers
