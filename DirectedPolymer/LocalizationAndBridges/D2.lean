module
public import DirectedPolymer.Frozen.GibbsOverlap.MeanConditionalOverlap
public import DirectedPolymer.Frozen.GibbsOverlap.OverlapBounds
public import DirectedPolymer.Frozen.GibbsOverlap.TwoPathOverlap
public import DirectedPolymer.Frozen.GibbsOverlap.VisitPartitionRatio
public import DirectedPolymer.Frozen.FiniteVolumeIdentities.PolymerMeasureEndpointProbability
import Lean.Elab.Tactic.Omega
set_option autoImplicit false
open scoped ENNReal Classical BigOperators
namespace DirectedPolymer
@[expose] public section

def pathSegmentIncrements {d : ℕ+} (m n s u : ℕ)
    (hms : m ≤ s) (hsu : s ≤ u) (hun : u ≤ n)
    (a : PathIncrements d (n - m)) : PathIncrements d (u - s) :=
  fun j => a ⟨s - m + j.val, by omega⟩

end
end DirectedPolymer
