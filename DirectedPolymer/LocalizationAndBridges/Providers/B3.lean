module

public import DirectedPolymer.LocalizationAndBridges.Proofs.Bridge

set_option autoImplicit false
open scoped ENNReal NNReal Classical BigOperators
namespace DirectedPolymer.Internal.LocalizationAndBridges.Providers
public section

theorem B3 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m ≤ n) (x y : LatticeSite d)
    (hPos : 0 < pointToPointPartitionFunction p w m n hmn x y)
    (hFinite : pointToPlanePartitionFunction p w m n hmn x ≠ ∞),
  let μ := polymerMeasure p w m n hmn x hFinite
  let E : Set (PathIncrements d (n - m)) :=
    {a | pathPosition m n x a ⟨n, hmn, le_rfl⟩ = y}
  ∃ (hF : pointToPointPartitionFunction p w m n hmn x y ≠ ∞)
    (h : ∃ a ∈ E, a ∈ μ.support),
    μ.filter E h = pointToPointPolymerMeasure p w m n hmn x y hPos hF
) := @DirectedPolymer.Internal.LocalizationAndBridges.Proofs.B3

end
end DirectedPolymer.Internal.LocalizationAndBridges.Providers
