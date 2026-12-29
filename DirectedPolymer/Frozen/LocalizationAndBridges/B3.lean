-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import DirectedPolymer.Frozen.GibbsOverlap.MeanConditionalOverlap
public import DirectedPolymer.Frozen.GibbsOverlap.OverlapBounds
public import DirectedPolymer.Frozen.GibbsOverlap.TwoPathOverlap
public import DirectedPolymer.Frozen.GibbsOverlap.VisitPartitionRatio
public import DirectedPolymer.Frozen.FiniteVolumeIdentities.PolymerMeasureEndpointProbability
import Lean.Elab.Tactic.Omega
public import DirectedPolymer.LocalizationAndBridges.D1
import DirectedPolymer.LocalizationAndBridges.Providers.B3

set_option autoImplicit false
open scoped ENNReal Classical BigOperators
namespace DirectedPolymer
@[expose] public section

theorem polymerMeasure_filter_endpoint_eq_pointToPointPolymerMeasure : (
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
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.LocalizationAndBridges.Providers.B3
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
