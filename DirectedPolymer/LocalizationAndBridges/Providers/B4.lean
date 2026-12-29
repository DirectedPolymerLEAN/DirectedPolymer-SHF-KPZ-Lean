module

public import DirectedPolymer.LocalizationAndBridges.Proofs.Bridge

set_option autoImplicit false
open scoped ENNReal NNReal Classical BigOperators
namespace DirectedPolymer.Internal.LocalizationAndBridges.Providers
public section

theorem B4 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m ≤ n) (x y : LatticeSite d)
    (hPos : 0 < pointToPointPartitionFunction p w m n hmn x y)
    (hFinite : pointToPointPartitionFunction p w m n hmn x y ≠ ∞)
    (s : ℕ) (hms : m ≤ s) (hsn : s ≤ n) (z : LatticeSite d),
  PMF.map (fun a => pathPosition m n x a ⟨s, hms, hsn⟩)
    (pointToPointPolymerMeasure p w m n hmn x y hPos hFinite) z =
    pointToPointPartitionFunction p w m s hms x z *
      pointToPointPartitionFunction p w s n hsn z y /
      pointToPointPartitionFunction p w m n hmn x y
) := @DirectedPolymer.Internal.LocalizationAndBridges.Proofs.B4

end
end DirectedPolymer.Internal.LocalizationAndBridges.Providers
