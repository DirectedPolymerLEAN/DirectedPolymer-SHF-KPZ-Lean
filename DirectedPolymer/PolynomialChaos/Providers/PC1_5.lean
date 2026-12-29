module

public import DirectedPolymer.PolynomialChaos.Providers.Support.ResultPC1_5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe uι uΩ uα uγ
namespace DirectedPolymer.Internal.PolynomialChaos.Providers
public section

theorem PC1_5 : (
∀ {ι : Type uι} {Ω : Type uΩ} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ι → Ω → ℝ)
  (hi : iIndepFun ξ P) (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0)
  (ψ : Finset ι → ℝ) (X : Ω → ℝ) (hX : HasPolynomialChaos P ξ ψ X)
  (φ : Finset ι → ℝ) (Y : Ω → ℝ) (hY : HasPolynomialChaos P ξ φ Y),
  (X =ᵐ[P] Y) ↔ ∀ A, 0 < (∏ i ∈ A, ∫ η, (ξ i η) ^ 2 ∂P) → ψ A = φ A
) := @DirectedPolymer.Internal.PolynomialChaos.Proofs.PC1_5

end
end DirectedPolymer.Internal.PolynomialChaos.Providers
