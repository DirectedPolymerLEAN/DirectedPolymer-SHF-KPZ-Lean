module

public import DirectedPolymer.PolynomialChaos.Providers.Support.ResultPC1_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe uι uΩ uα uγ
namespace DirectedPolymer.Internal.PolynomialChaos.Providers
public section

theorem PC1_4 : (
∀ {ι : Type uι} {Ω : Type uΩ} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (ξ ξ' : ι → Ω → ℝ)
  (hi : iIndepFun (fun i η => (ξ i η, ξ' i η)) P)
  (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0) (h₀' : ∀ i, ∫ η, ξ' i η ∂P = 0)
  (ψ : Finset ι → ℝ) (X : Ω → ℝ) (hX : HasPolynomialChaos P ξ ψ X)
  (φ : Finset ι → ℝ) (Y : Ω → ℝ) (hY : HasPolynomialChaos P ξ' φ Y),
  let w := fun A => ψ A * φ A * (∏ i ∈ A, ∫ η, ξ i η * ξ' i η ∂P)
  HasSum w (∫ η, X η * Y η ∂P) ∧
  HasSum (fun A => if A = ∅ then 0 else w A) (cov[X, Y; P])
) := @DirectedPolymer.Internal.PolynomialChaos.Proofs.PC1_4

end
end DirectedPolymer.Internal.PolynomialChaos.Providers
