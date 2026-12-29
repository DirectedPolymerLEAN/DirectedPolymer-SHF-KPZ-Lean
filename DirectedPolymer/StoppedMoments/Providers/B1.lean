module

public import DirectedPolymer.StoppedMoments.Providers.Support.ResultB1

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal BigOperators Topology
universe u v
namespace DirectedPolymer.Internal.StoppedMoments.Providers
@[expose] public section

theorem B1 : (
∀ {Ω : Type u} (W : ℕ → Ω → ℝ≥0∞) (A : ℝ≥0∞) (ζ : Ω),
  let τ := firstCrossingTime W A
  let H := valueAtFirstCrossing W A
  (∀ n : ℕ, τ ζ = (n : WithTop ℕ) ↔
    1 ≤ n ∧ A ≤ W n ζ ∧ ∀ k : ℕ, 1 ≤ k → k < n → W k ζ < A) ∧
  (τ ζ = ⊤ ↔ ∀ n : ℕ, 1 ≤ n → W n ζ < A) ∧
  (τ ζ = ⊤ → H ζ = 0) ∧
  (∀ n : ℕ, τ ζ = (n : WithTop ℕ) → H ζ = W n ζ)
) := @DirectedPolymer.Internal.StoppedMoments.Proofs.B1

end
end DirectedPolymer.Internal.StoppedMoments.Providers
