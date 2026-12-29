-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import DirectedPolymer.Frozen.GibbsOverlap.MeanConditionalOverlap
public import DirectedPolymer.Frozen.GibbsOverlap.OverlapBounds
public import DirectedPolymer.Frozen.GibbsOverlap.TwoPathOverlap
public import DirectedPolymer.Frozen.GibbsOverlap.VisitPartitionRatio
public import DirectedPolymer.Frozen.FiniteVolumeIdentities.PolymerMeasureEndpointProbability
import Lean.Elab.Tactic.Omega
public import DirectedPolymer.LocalizationAndBridges.D1
import DirectedPolymer.LocalizationAndBridges.Providers.B2

set_option autoImplicit false
open scoped ENNReal Classical BigOperators
namespace DirectedPolymer
@[expose] public section

theorem pointToPointPolymerMeasure_apply : (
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
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.LocalizationAndBridges.Providers.B2
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
