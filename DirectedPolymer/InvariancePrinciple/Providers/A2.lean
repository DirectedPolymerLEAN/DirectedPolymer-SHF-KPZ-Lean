module

public import DirectedPolymer.InvariancePrinciple.Providers.Support.ResultA2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.InvariancePrinciple.Providers
@[expose] public section

theorem A2 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (w : (ℕ+ × LatticeSite d) → Ω → ℝ) (hIndep : iIndepFun w P)
  (hInt : ∀ j, Integrable (w j) P) (hPos : ∀ j, ∀ᵐ η ∂P, 0 ≤ w j η)
  (hMean : ∀ j, (∫ η, w j η ∂P) = 1) (x : LatticeSite d)
  (N : ℕ) (F : (ℕ → LatticeSite d) → ℝ)
  (hF : Integrable F (referenceWalkIncrementLaw p)) (hFm : Measurable F),
  (∀ᵐ η ∂P, Integrable (fun b => F b * ∏ j : Fin N, w (⟨j.val + 1, Nat.succ_pos _⟩,
      x + ∑ i ∈ Finset.range (j.val + 1), b i) η) (referenceWalkIncrementLaw p)) ∧
  Integrable (fun η => weightedPathExpectation p (fun j => w j η) x N F) P ∧
  (∫ η, weightedPathExpectation p (fun j => w j η) x N F ∂P) =
    ∫ b, F b ∂referenceWalkIncrementLaw p
) := @DirectedPolymer.Internal.InvariancePrinciple.Proofs.A2

end
end DirectedPolymer.Internal.InvariancePrinciple.Providers
