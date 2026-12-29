module

public import DirectedPolymer.PolynomialChaos.Providers.Support.ResultPC1_3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe uι uΩ uα uγ
namespace DirectedPolymer.Internal.PolynomialChaos.Providers
public section

theorem PC1_3 : (
∀ {ι : Type uι} {Ω : Type uΩ} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ι → Ω → ℝ)
  (hi : iIndepFun ξ P) (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0)
  (ψ : Finset ι → ℝ) (X : Ω → ℝ) (hX : HasPolynomialChaos P ξ ψ X),
  let w := fun A => (ψ A) ^ 2 * (∏ i ∈ A, ∫ η, (ξ i η) ^ 2 ∂P)
  (∫ η, X η ∂P) = ψ ∅ ∧
  HasSum w (∫ η, (X η) ^ 2 ∂P) ∧
  HasSum (fun A => if A = ∅ then 0 else w A) (Var[X; P])
) := @DirectedPolymer.Internal.PolynomialChaos.Proofs.PC1_3

end
end DirectedPolymer.Internal.PolynomialChaos.Providers
