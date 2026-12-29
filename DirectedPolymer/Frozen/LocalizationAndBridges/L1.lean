-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import DirectedPolymer.Frozen.GibbsOverlap.MeanConditionalOverlap
public import DirectedPolymer.Frozen.GibbsOverlap.OverlapBounds
public import DirectedPolymer.Frozen.GibbsOverlap.TwoPathOverlap
public import DirectedPolymer.Frozen.GibbsOverlap.VisitPartitionRatio
public import DirectedPolymer.Frozen.FiniteVolumeIdentities.PolymerMeasureEndpointProbability
import Lean.Elab.Tactic.Omega
import DirectedPolymer.LocalizationAndBridges.Providers.L1

set_option autoImplicit false
open scoped ENNReal Classical BigOperators
namespace DirectedPolymer
@[expose] public section

theorem conditionalOverlap_sq_le_expectedIntervalOverlap : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m N : ℕ) (hmN : m ≤ N) (x : LatticeSite d)
    (hFinite : pointToPlanePartitionFunction p w m N hmN x ≠ ∞)
    (a b : ℕ) (hma : m ≤ a) (hab : a ≤ b) (hbN : b ≤ N),
  let r := conditionalOverlap p w m N hmN x hFinite a b hma hab hbN
  let R := expectedIntervalOverlap p w m N hmN x hFinite a b hma hab hbN
  ∀ s : PathIncrements d (N - m), (r s) ^ 2 ≤ R
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.LocalizationAndBridges.Providers.L1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
