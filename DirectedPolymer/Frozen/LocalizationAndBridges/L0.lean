-- FROZEN_ANCHOR_PREFIX_BEGIN
module
public import DirectedPolymer.Frozen.GibbsOverlap.MeanConditionalOverlap
public import DirectedPolymer.Frozen.GibbsOverlap.OverlapBounds
public import DirectedPolymer.Frozen.GibbsOverlap.TwoPathOverlap
public import DirectedPolymer.Frozen.GibbsOverlap.VisitPartitionRatio
public import DirectedPolymer.Frozen.FiniteVolumeIdentities.PolymerMeasureEndpointProbability
import Lean.Elab.Tactic.Omega
import DirectedPolymer.LocalizationAndBridges.Providers.L0

set_option autoImplicit false
open scoped ENNReal Classical BigOperators
namespace DirectedPolymer
@[expose] public section

theorem expected_overlap_bounds_for_path_law : (
∀ {α X ι : Type} [Countable α] [Countable X] [Fintype ι] [Nonempty ι]
    (μ : PMF α) (position : ι → α → X) (S : Set α) (_hS : μ.support ⊆ S),
  let r : α → ℝ := fun a =>
    (∑ k : ι, (PMF.map (position k) μ (position k a)).toReal) / (Fintype.card ι : ℝ)
  let R : ℝ :=
    (∑ k : ι, ∑' y : X, (PMF.map (position k) μ y).toReal ^ 2) / (Fintype.card ι : ℝ)
  (⨆ a : S, r a.val) ^ 2 ≤ R ∧ R ≤ (⨆ a : S, r a.val)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.LocalizationAndBridges.Providers.L0
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
