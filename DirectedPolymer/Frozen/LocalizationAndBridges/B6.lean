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
import DirectedPolymer.LocalizationAndBridges.Providers.B6

set_option autoImplicit false
open scoped ENNReal Classical BigOperators
namespace DirectedPolymer
@[expose] public section

theorem polymerMeasure_filter_two_positions : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N hmN x ≠ ∞)
    (s u : ℕ) (hms : m ≤ s) (hsu : s ≤ u) (huN : u ≤ N)
    (y z : LatticeSite d),
  let μ := polymerMeasure p w m N hmN x hFinite
  let E : Set (PathIncrements d (N - m)) := {a |
    pathPosition m N x a ⟨s, hms, hsu.trans huN⟩ = y ∧
    pathPosition m N x a ⟨u, hms.trans hsu, huN⟩ = z}
  ∀ h : ∃ a ∈ E, a ∈ μ.support,
    ∃ (hp₁ : 0 < pointToPointPartitionFunction p w m s hms x y)
      (hf₁ : pointToPointPartitionFunction p w m s hms x y ≠ ∞)
      (hp₂ : 0 < pointToPointPartitionFunction p w s u hsu y z)
      (hf₂ : pointToPointPartitionFunction p w s u hsu y z ≠ ∞)
      (hf₃ : pointToPlanePartitionFunction p w u N huN z ≠ ∞),
      ∀ (a : PathIncrements d (s - m)) (b : PathIncrements d (u - s))
        (c : PathIncrements d (N - u)),
        PMF.map (fun q =>
          (pathSegmentIncrements m N m s le_rfl hms (hsu.trans huN) q,
           pathSegmentIncrements m N s u hms hsu huN q,
           pathSegmentIncrements m N u N (hms.trans hsu) huN le_rfl q))
          (μ.filter E h) (a,b,c) =
          pointToPointPolymerMeasure p w m s hms x y hp₁ hf₁ a *
          pointToPointPolymerMeasure p w s u hsu y z hp₂ hf₂ b *
          polymerMeasure p w u N huN z hf₃ c
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.LocalizationAndBridges.Providers.B6
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
