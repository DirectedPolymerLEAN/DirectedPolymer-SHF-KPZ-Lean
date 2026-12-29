module

public import DirectedPolymer.LocalizationAndBridges.Proofs.Localization

set_option autoImplicit false
open scoped ENNReal NNReal Classical BigOperators
namespace DirectedPolymer.Internal.LocalizationAndBridges.Providers
public section

theorem L0 : (
∀ {α X ι : Type} [Countable α] [Countable X] [Fintype ι] [Nonempty ι]
    (μ : PMF α) (position : ι → α → X) (S : Set α) (_hS : μ.support ⊆ S),
  let r : α → ℝ := fun a =>
    (∑ k : ι, (PMF.map (position k) μ (position k a)).toReal) / (Fintype.card ι : ℝ)
  let R : ℝ :=
    (∑ k : ι, ∑' y : X, (PMF.map (position k) μ y).toReal ^ 2) / (Fintype.card ι : ℝ)
  (⨆ a : S, r a.val) ^ 2 ≤ R ∧ R ≤ (⨆ a : S, r a.val)
) := @DirectedPolymer.Internal.LocalizationAndBridges.Proofs.L0

end
end DirectedPolymer.Internal.LocalizationAndBridges.Providers
