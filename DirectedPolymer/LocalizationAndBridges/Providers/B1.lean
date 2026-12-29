module

public import DirectedPolymer.LocalizationAndBridges.Proofs.Bridge

set_option autoImplicit false
open scoped ENNReal NNReal Classical BigOperators
namespace DirectedPolymer.Internal.LocalizationAndBridges.Providers
public section

theorem B1 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m ≤ n) (x y : LatticeSite d),
  0 < pointToPointPartitionFunction p w m n hmn x y ↔
    ∃ a : PathIncrements d (n - m), referencePathProbability p a ≠ 0 ∧
      pathPosition m n x a ⟨n, hmn, le_rfl⟩ = y
) := @DirectedPolymer.Internal.LocalizationAndBridges.Proofs.B1

end
end DirectedPolymer.Internal.LocalizationAndBridges.Providers
