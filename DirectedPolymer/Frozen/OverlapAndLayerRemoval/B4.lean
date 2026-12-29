-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointOverlap
public import Mathlib.Probability.Distributions.Gaussian.Real

public import DirectedPolymer.OverlapAndLayerRemoval.WeightWithoutTimeLayer
import DirectedPolymer.OverlapAndLayerRemoval.Providers.B4

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
@[expose] public section

theorem expected_overlap_after_reweighting_ge : (
∀ {ι : Type v} [Countable ι] {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (π : ι → ℝ)
  (hπ : ∀ i, 0 ≤ π i) (hSum : HasSum π 1)
  (Y : ι → Ω → ℝ) (hPos : ∀ i, ∀ᵐ η ∂P, 0 < Y i η)
  (hInt : ∀ i, Integrable (Y i) P) (hMean : ∀ i, (∫ η, Y i η ∂P) = 1),
  let Z : Ω → ℝ := fun η => ∑' i, π i * Y i η
  let q : ι → Ω → ℝ := fun i η => π i * Y i η / Z η
  let R : Ω → ℝ := fun η => ∑' i, q i η ^ 2
  (∀ᵐ η ∂P, Summable (fun i => π i * Y i η) ∧ 0 < Z η ∧
    HasSum (fun i => q i η) 1 ∧ Summable (fun i => q i η ^ 2)) ∧
  Integrable R P ∧
  ∀ a : ℝ, 0 ≤ a → (∀ i, a ≤ ∫ η, Y i η ^ (2 / 3 : ℝ) ∂P) →
    a ^ 3 * (∑' i, π i ^ 2) ≤ ∫ η, R η ∂P
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.OverlapAndLayerRemoval.Providers.expected_overlap_after_reweighting_ge
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
