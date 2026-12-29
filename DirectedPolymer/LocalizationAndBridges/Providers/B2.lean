module

public import DirectedPolymer.LocalizationAndBridges.Proofs.Bridge

set_option autoImplicit false
open scoped ENNReal NNReal Classical BigOperators
namespace DirectedPolymer.Internal.LocalizationAndBridges.Providers
public section

theorem B2 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m ≤ n) (x y : LatticeSite d)
    (hPos : 0 < pointToPointPartitionFunction p w m n hmn x y)
    (hFinite : pointToPointPartitionFunction p w m n hmn x y ≠ ∞)
    (a : PathIncrements d (n - m)),
  pointToPointPolymerMeasure p w m n hmn x y hPos hFinite a =
    if pathPosition m n x a ⟨n, hmn, le_rfl⟩ = y then
      unnormalizedPolymerWeight p w m n hmn x a /
        pointToPointPartitionFunction p w m n hmn x y
    else 0
) := @DirectedPolymer.Internal.LocalizationAndBridges.Proofs.B2

end
end DirectedPolymer.Internal.LocalizationAndBridges.Providers
