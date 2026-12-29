module

public import DirectedPolymer.StrongDisorderGap.Providers.Support.ResultB1

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer.Internal.StrongDisorderGap.Providers
@[expose] public section

theorem B1 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d)) (n₀ : ℕ) (x y : LatticeSite d),
  let G := truncatedCollisionGreenFunction p
  G n₀ x y = G n₀ y x ∧ (∑' z : LatticeSite d, G n₀ x z) = (n₀ : ℝ≥0∞) ∧
  G n₀ x x = G n₀ 0 0 ∧
  (⨆ k : ℕ, G k x y) = referenceWalkCollisionGreenFunctionFromSites p x y ∧
  (⨆ k : ℕ, G k x x) = referenceWalkCollisionGreenFunction p
) := @DirectedPolymer.Internal.StrongDisorderGap.Proofs.B1

end
end DirectedPolymer.Internal.StrongDisorderGap.Providers
