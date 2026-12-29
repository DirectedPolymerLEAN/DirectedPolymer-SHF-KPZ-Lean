module

public import DirectedPolymer.LocalizationAndBridges.Proofs.Bridge

set_option autoImplicit false
open scoped ENNReal NNReal Classical BigOperators
namespace DirectedPolymer.Internal.LocalizationAndBridges.Providers
public section

theorem B5 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N hmN x ≠ ∞)
    (s u : ℕ) (hms : m ≤ s) (hsu : s ≤ u) (huN : u ≤ N)
    (y z : LatticeSite d),
  PMF.map (fun a =>
      (pathPosition m N x a ⟨s, hms, hsu.trans huN⟩,
       pathPosition m N x a ⟨u, hms.trans hsu, huN⟩))
    (polymerMeasure p w m N hmN x hFinite) (y,z) =
    pointToPointPartitionFunction p w m s hms x y *
      pointToPointPartitionFunction p w s u hsu y z *
      pointToPlanePartitionFunction p w u N huN z /
      pointToPlanePartitionFunction p w m N hmN x
) := @DirectedPolymer.Internal.LocalizationAndBridges.Proofs.B5

end
end DirectedPolymer.Internal.LocalizationAndBridges.Providers
