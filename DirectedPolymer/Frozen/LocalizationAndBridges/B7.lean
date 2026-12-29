-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import DirectedPolymer.Frozen.GibbsOverlap.MeanConditionalOverlap
public import DirectedPolymer.Frozen.GibbsOverlap.OverlapBounds
public import DirectedPolymer.Frozen.GibbsOverlap.TwoPathOverlap
public import DirectedPolymer.Frozen.GibbsOverlap.VisitPartitionRatio
public import DirectedPolymer.Frozen.FiniteVolumeIdentities.PolymerMeasureEndpointProbability
import Lean.Elab.Tactic.Omega
public import DirectedPolymer.LocalizationAndBridges.D1
public import DirectedPolymer.LocalizationAndBridges.D2
import DirectedPolymer.LocalizationAndBridges.Providers.B7

set_option autoImplicit false
open scoped ENNReal Classical BigOperators
namespace DirectedPolymer
@[expose] public section

theorem pointToPointPolymerMeasure_filter_two_positions : (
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
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.LocalizationAndBridges.Providers.B7
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
