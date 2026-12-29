module

public import DirectedPolymer.PolynomialChaos.Providers.Support.ResultPC1_6

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe uι uΩ uα uγ
namespace DirectedPolymer.Internal.PolynomialChaos.Providers
public section

theorem PC1_6 : (
∀ {ι : Type uι} {Ω : Type uΩ} [MeasurableSpace Ω]
  (P : Measure Ω) (ξ : ι → Ω → ℝ)
  (ψ : Finset ι → ℝ) (X : Ω → ℝ) (hX : HasPolynomialChaos P ξ ψ X)
  (Λ : ℕ → Finset ι) (hΛ : ∀ i, ∀ᶠ n in atTop, i ∈ Λ n),
  Tendsto (fun n => eLpNorm (fun η =>
    X η - ∑ A ∈ (Λ n).powerset, ψ A * chaosMonomial ξ A η) 2 P) atTop (𝓝 0)
) := @DirectedPolymer.Internal.PolynomialChaos.Proofs.PC1_6

end
end DirectedPolymer.Internal.PolynomialChaos.Providers
