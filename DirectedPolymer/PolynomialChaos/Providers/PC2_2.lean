module

public import DirectedPolymer.PolynomialChaos.Providers.Support.ResultPC2_2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe uι uΩ uα uγ
namespace DirectedPolymer.Internal.PolynomialChaos.Providers
public section

theorem PC2_2 : (
∀ {ι : Type uι} {Ω : Type uΩ} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ℱ : ι → MeasurableSpace Ω) (hle : ∀ i, ℱ i ≤ ‹MeasurableSpace Ω›)
  (hi : iIndep ℱ P) (ξ : ι → Ω → ℝ) (hm : ∀ i, Measurable[ℱ i] (ξ i))
  (h₀ : ∀ i, ∫ η, ξ i η ∂P = 0)
  (ψ : Finset ι → ℝ) (X : Ω → ℝ) (hX : HasPolynomialChaos P ξ ψ X)
  (J : Set ι),
  let Y := P[X | ⨆ i ∈ J, ℱ i]
  HasPolynomialChaos P ξ (fun A => if (↑A : Set ι) ⊆ J then ψ A else 0) Y ∧
  HasSum (fun A : Finset ι => if (↑A : Set ι) ⊆ J then 0 else (ψ A) ^ 2 * (∏ i ∈ A, ∫ η, (ξ i η) ^ 2 ∂P))
    (∫ η, (X η - Y η) ^ 2 ∂P)
) := @DirectedPolymer.Internal.PolynomialChaos.Proofs.PC2_2

end
end DirectedPolymer.Internal.PolynomialChaos.Providers
