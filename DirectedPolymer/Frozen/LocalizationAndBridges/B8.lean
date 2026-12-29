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
import DirectedPolymer.LocalizationAndBridges.Providers.B8

set_option autoImplicit false
open scoped ENNReal Classical BigOperators
namespace DirectedPolymer
@[expose] public section

theorem pathSegmentIncrements_given_exterior : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
    (w : ℕ+ × LatticeSite d → {r : ℝ // 0 < r})
    (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d)
    (μ : PMF (PathIncrements d (n - m)))
    (_hμ : (∃ hf : pointToPlanePartitionFunction p w m n hmn x ≠ ∞,
              μ = polymerMeasure p w m n hmn x hf) ∨
          (∃ (v : LatticeSite d) (hp : 0 < pointToPointPartitionFunction p w m n hmn x v)
             (hf : pointToPointPartitionFunction p w m n hmn x v ≠ ∞),
              μ = pointToPointPolymerMeasure p w m n hmn x v hp hf))
    (s u : ℕ) (hms : m ≤ s) (hsu : s ≤ u) (hun : u ≤ n)
    (y z : LatticeSite d)
    (left : PathIncrements d (s - m)) (right : PathIncrements d (n - u)),
  let E : Set (PathIncrements d (n - m)) := {a |
    pathPosition m n x a ⟨s, hms, hsu.trans hun⟩ = y ∧
    pathPosition m n x a ⟨u, hms.trans hsu, hun⟩ = z ∧
    pathSegmentIncrements m n m s le_rfl hms (hsu.trans hun) a = left ∧
    pathSegmentIncrements m n u n (hms.trans hsu) hun le_rfl a = right}
  ∀ h : ∃ a ∈ E, a ∈ μ.support,
    ∃ (hp : 0 < pointToPointPartitionFunction p w s u hsu y z)
      (hf : pointToPointPartitionFunction p w s u hsu y z ≠ ∞),
      PMF.map (pathSegmentIncrements m n s u hms hsu hun) (μ.filter E h) =
        pointToPointPolymerMeasure p w s u hsu y z hp hf
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.LocalizationAndBridges.Providers.B8
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
