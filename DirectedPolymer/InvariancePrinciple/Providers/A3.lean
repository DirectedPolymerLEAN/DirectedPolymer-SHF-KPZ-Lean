module

public import DirectedPolymer.InvariancePrinciple.Providers.Support.ResultA3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.InvariancePrinciple.Providers
@[expose] public section

theorem A3 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (w : (ℕ+ × LatticeSite d) → Ω → ℝ) (hIndep : iIndepFun w P)
  (hInt : ∀ j, Integrable (w j) P) (hPos : ∀ j, ∀ᵐ η ∂P, 0 ≤ w j η)
  (hMean : ∀ j, (∫ η, w j η ∂P) = 1) (x : LatticeSite d)
  (m N : ℕ) (hmN : m ≤ N)
  (F G : (ℕ → LatticeSite d) → ℝ) (hF : Measurable F) (hG : Measurable G)
  (h0 : ∀ b, 0 ≤ F b) (hFG : ∀ b, F b ≤ G b)
  (hIntG : Integrable G (referenceWalkIncrementLaw p)),
  let W := fun η n f => weightedPathExpectation p (fun j => w j η) x n f
  (∫ η, |W η N F - W η m F| ∂P) ≤ ∫ η, |W η N G - W η m G| ∂P
) := @DirectedPolymer.Internal.InvariancePrinciple.Proofs.A3

end
end DirectedPolymer.Internal.InvariancePrinciple.Providers
