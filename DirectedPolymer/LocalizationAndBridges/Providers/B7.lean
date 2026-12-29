module

public import DirectedPolymer.LocalizationAndBridges.Proofs.Bridge

set_option autoImplicit false
open scoped ENNReal NNReal Classical BigOperators
namespace DirectedPolymer.Internal.LocalizationAndBridges.Providers
public section

theorem B7 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m ≤ n) (x v : LatticeSite d)
    (hPos : 0 < pointToPointPartitionFunction p w m n hmn x v)
    (hFinite : pointToPointPartitionFunction p w m n hmn x v ≠ ∞)
    (s u : ℕ) (hms : m ≤ s) (hsu : s ≤ u) (hun : u ≤ n)
    (y z : LatticeSite d),
  let μ := pointToPointPolymerMeasure p w m n hmn x v hPos hFinite
  let E : Set (PathIncrements d (n - m)) := {a |
    pathPosition m n x a ⟨s, hms, hsu.trans hun⟩ = y ∧
    pathPosition m n x a ⟨u, hms.trans hsu, hun⟩ = z}
  ∀ h : ∃ a ∈ E, a ∈ μ.support,
    ∃ (hp₁ : 0 < pointToPointPartitionFunction p w m s hms x y)
      (hf₁ : pointToPointPartitionFunction p w m s hms x y ≠ ∞)
      (hp₂ : 0 < pointToPointPartitionFunction p w s u hsu y z)
      (hf₂ : pointToPointPartitionFunction p w s u hsu y z ≠ ∞)
      (hp₃ : 0 < pointToPointPartitionFunction p w u n hun z v)
      (hf₃ : pointToPointPartitionFunction p w u n hun z v ≠ ∞),
      ∀ (a : PathIncrements d (s - m)) (b : PathIncrements d (u - s))
        (c : PathIncrements d (n - u)),
        PMF.map (fun q =>
          (pathSegmentIncrements m n m s le_rfl hms (hsu.trans hun) q,
           pathSegmentIncrements m n s u hms hsu hun q,
           pathSegmentIncrements m n u n (hms.trans hsu) hun le_rfl q))
          (μ.filter E h) (a,b,c) =
          pointToPointPolymerMeasure p w m s hms x y hp₁ hf₁ a *
          pointToPointPolymerMeasure p w s u hsu y z hp₂ hf₂ b *
          pointToPointPolymerMeasure p w u n hun z v hp₃ hf₃ c
) := @DirectedPolymer.Internal.LocalizationAndBridges.Proofs.B7

end
end DirectedPolymer.Internal.LocalizationAndBridges.Providers
