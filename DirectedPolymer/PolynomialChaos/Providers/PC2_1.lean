module

public import DirectedPolymer.PolynomialChaos.Providers.Support.ResultPC2_1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe uι uΩ uα uγ
namespace DirectedPolymer.Internal.PolynomialChaos.Providers
public section

theorem PC2_1 : (
∀ {ι : Type uι} {Ω : Type uΩ} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ι → Ω → ℝ)
  (hi : iIndepFun ξ P) (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0)
  (ψ : Finset ι → ℝ) (X : Ω → ℝ) (hX : HasPolynomialChaos P ξ ψ X)
  (𝒜 : Set (Finset ι)),
  ∃ Y, HasPolynomialChaos P ξ (𝒜.indicator ψ) Y ∧
    HasPolynomialChaos P ξ (𝒜ᶜ.indicator ψ) (fun η => X η - Y η) ∧
    (∫ η, Y η * (X η - Y η) ∂P) = 0 ∧
    HasSum (fun A => if A ∈ 𝒜 then 0 else (ψ A) ^ 2 * (∏ i ∈ A, ∫ η, (ξ i η) ^ 2 ∂P))
      (∫ η, (X η - Y η) ^ 2 ∂P)
) := @DirectedPolymer.Internal.PolynomialChaos.Proofs.PC2_1

end
end DirectedPolymer.Internal.PolynomialChaos.Providers
