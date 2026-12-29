-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import DirectedPolymer.Frozen.GibbsOverlap.MeanConditionalOverlap
public import DirectedPolymer.Frozen.GibbsOverlap.OverlapBounds
public import DirectedPolymer.Frozen.GibbsOverlap.TwoPathOverlap
public import DirectedPolymer.Frozen.GibbsOverlap.VisitPartitionRatio
public import DirectedPolymer.Frozen.FiniteVolumeIdentities.PolymerMeasureEndpointProbability
import Lean.Elab.Tactic.Omega
public import DirectedPolymer.LocalizationAndBridges.D1
import DirectedPolymer.LocalizationAndBridges.Providers.B5

set_option autoImplicit false
open scoped ENNReal Classical BigOperators
namespace DirectedPolymer
@[expose] public section

theorem polymerMeasure_two_positions : (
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
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.LocalizationAndBridges.Providers.B5
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
