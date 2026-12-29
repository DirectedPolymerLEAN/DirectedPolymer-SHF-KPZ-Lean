module

public import DirectedPolymer.PolynomialChaos.Providers.Support.ResultPC2_4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe uι uΩ uα uγ
namespace DirectedPolymer.Internal.PolynomialChaos.Providers
public section

theorem PC2_4 : (
∀ {ι : Type uι} {Ω : Type uΩ} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (ξ ξ' : ι → Ω → ℝ) (B : ι → Ω → Bool)
  (hi : iIndepFun (fun i η => (ξ i η, ξ' i η, B i η)) P)
  (hp : ∀ i, IndepFun (ξ i) (ξ' i) P)
  (hb : ∀ i, IndepFun (fun η => (ξ i η, ξ' i η)) (B i) P)
  (hlaw : ∀ i, IdentDistrib (ξ i) (ξ' i) P P)
  (hm : ∀ i, Measurable (B i)) (δ : ℝ)
  (hδ : ∀ i, P.real {η | B i η = true} = δ)
  (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0)
  (ψ : Finset ι → ℝ) (X : Ω → ℝ) (hX : HasPolynomialChaos P ξ ψ X),
  let ζ := fun i η => if B i η then ξ' i η else ξ i η
  let w := fun k : ℕ =>
    ∑' A : Finset ι, if A.card = k then (ψ A) ^ 2 * (∏ i ∈ A, ∫ η, (ξ i η) ^ 2 ∂P) else 0
  (∀ k : ℕ, Summable (fun A : Finset ι =>
    if A.card = k then (ψ A) ^ 2 * (∏ i ∈ A, ∫ η, (ξ i η) ^ 2 ∂P) else 0)) ∧
  HasSum (fun k : ℕ => w (k + 1)) (Var[X; P]) ∧
  (∃ Y, HasPolynomialChaos P ζ ψ Y) ∧
  ∀ Y, HasPolynomialChaos P ζ ψ Y → Var[Y; P] = Var[X; P] ∧
    HasSum (fun k : ℕ => (1 - δ) ^ (k + 1) * w (k + 1)) (cov[X, Y; P])
) := @DirectedPolymer.Internal.PolynomialChaos.Proofs.PC2_4

end
end DirectedPolymer.Internal.PolynomialChaos.Providers
