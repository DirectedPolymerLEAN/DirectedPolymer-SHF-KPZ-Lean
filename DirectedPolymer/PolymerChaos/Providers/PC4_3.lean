module

public import DirectedPolymer.PolymerChaos.Providers.Support.ResultPC4_3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u uι
namespace DirectedPolymer.Internal.PolymerChaos.Providers
public section

theorem PC4_3 : (
∀ {ι : Type uι} {Ω : Type u} [MeasurableSpace Ω] (ν : Measure ℝ) [IsProbabilityMeasure ν]
  (β : ℝ) (hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν)
  (hσ : normalizedDisorderWeightVariance ν β hExp < ⊤)
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : ι → Ω → ℝ) (hIndep : iIndepFun ω P) (hLaw : ∀ i, IdentDistrib (ω i) id P ν),
  let ξ := fun i η => (normalizedDisorderWeight ν β hExp (ω i η)).val - 1
  let σSq := (normalizedDisorderWeightVariance ν β hExp).toReal
  iIndepFun ξ P ∧ (∀ i, MemLp (ξ i) 2 P) ∧ (∀ i, ∫ η, ξ i η ∂P = 0) ∧
    (∀ i, ∫ η, ξ i η ^ 2 ∂P = σSq)
) := @DirectedPolymer.Internal.PolymerChaos.Proofs.PC4_3

end
end DirectedPolymer.Internal.PolymerChaos.Providers
