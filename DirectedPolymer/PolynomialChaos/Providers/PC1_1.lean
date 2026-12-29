module

public import DirectedPolymer.PolynomialChaos.Providers.Support.ResultPC1_1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe uι uΩ uα uγ
namespace DirectedPolymer.Internal.PolynomialChaos.Providers
public section

theorem PC1_1 : (
∀ {ι : Type uι} {Ω : Type uΩ} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (ξ ξ' : ι → Ω → ℝ)
  (hi : iIndepFun (fun i η => (ξ i η, ξ' i η)) P)
  (h₂ : ∀ i, MemLp (ξ i) 2 P) (h₂' : ∀ i, MemLp (ξ' i) 2 P)
  (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0) (h₀' : ∀ i, ∫ η, ξ' i η ∂P = 0) (A B : Finset ι),
  MemLp (chaosMonomial ξ A) 2 P ∧ MemLp (chaosMonomial ξ' B) 2 P ∧
  (∫ η, chaosMonomial ξ A η * chaosMonomial ξ' B η ∂P) =
    if A = B then ∏ i ∈ A, ∫ η, ξ i η * ξ' i η ∂P else 0
) := @DirectedPolymer.Internal.PolynomialChaos.Proofs.PC1_1

end
end DirectedPolymer.Internal.PolynomialChaos.Providers
