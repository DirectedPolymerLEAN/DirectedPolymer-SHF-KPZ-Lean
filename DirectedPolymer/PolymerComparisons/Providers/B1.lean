module

public import DirectedPolymer.PolymerComparisons.Providers.Support.ResultB1

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer.Internal.PolymerComparisons.Providers
@[expose] public section

theorem B1 : (
∀ {d : ℕ+}
  (p : PMF (LatticeSite d)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d),
  let μ := normalizedPointToPlanePartitionFunctionLaw p ν β hExp (n - m)
  μ = P.map (fun ζ => (normalizedPointToPlanePartitionFunction p ν β hExp
    (fun j => ω j ζ) m n hmn x).toReal) ∧
  IsProbabilityMeasure μ ∧ (∀ᵐ w ∂μ, 0 < w) ∧
  Integrable (id : ℝ → ℝ) μ ∧ (∫ w, w ∂μ) = 1
) := @DirectedPolymer.Internal.PolymerComparisons.Proofs.B1

end
end DirectedPolymer.Internal.PolymerComparisons.Providers
