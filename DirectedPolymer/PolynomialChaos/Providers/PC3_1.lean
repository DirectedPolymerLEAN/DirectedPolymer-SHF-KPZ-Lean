module

public import DirectedPolymer.PolynomialChaos.Providers.Support.ResultPC3_1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe uι uΩ uα uγ
namespace DirectedPolymer.Internal.PolynomialChaos.Providers
public section

theorem PC3_1 : (
∀ {ι : Type uι} [DecidableEq ι] {Ω : Type uΩ} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ι → Ω → ℝ)
  (hi : iIndepFun ξ P) (h₂ : ∀ i, MemLp (ξ i) 2 P)
  (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0)
  {α : Type uα} (c : α → ℝ) (S : α → Finset ι)
  (hc : Summable (fun a => |c a| * ∏ i ∈ S a, Real.sqrt (1 + ∫ η, (ξ i η) ^ 2 ∂P))),
  let ψ := fun A : Finset ι => ∑' a, if A ⊆ S a then c a else 0
  let W := fun a η => c a * ∏ i ∈ S a, (1 + ξ i η)
  (∀ A : Finset ι, Summable (fun a => if A ⊆ S a then c a else 0)) ∧
  (∀ᵐ η ∂P, Summable (fun a => W a η)) ∧
  HasPolynomialChaos P ξ ψ (fun η => ∑' a, W a η) ∧
  (∫ η, ∑' a, W a η ∂P) = ∑' a, c a
) := @DirectedPolymer.Internal.PolynomialChaos.Proofs.PC3_1

end
end DirectedPolymer.Internal.PolynomialChaos.Providers
