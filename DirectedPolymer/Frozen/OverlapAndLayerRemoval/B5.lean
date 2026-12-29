-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointOverlap
public import Mathlib.Probability.Distributions.Gaussian.Real

public import DirectedPolymer.OverlapAndLayerRemoval.WeightWithoutTimeLayer
import DirectedPolymer.OverlapAndLayerRemoval.Providers.B5

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
@[expose] public section

theorem weightedMean_neg_log_expectation_le_expected_overlap_on_Icc : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (b : ℝ) (hb : 0 < b)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (hB : Integrable (fun r : ℝ => Real.exp (b * r)) ν)
  (ε : ℝ) (hε : 0 ≤ ε)
  (hTwo : ε = 0 → Integrable (fun r : ℝ => Real.exp ((2 * b) * r)) ν),
  ∃ C : ℝ, 0 < C ∧
  ∀ β ∈ Set.Icc (0 : ℝ) b, ∃ hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν,
  ∀ {ι : Type v} [Countable ι] {Ω : Type u} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P] (π : ι → ℝ)
  (hπ : ∀ i, 0 ≤ π i) (hSum : HasSum π 1)
  (ξ : ι → Ω → ℝ) (hIndep : iIndepFun ξ P)
  (hLaw : ∀ i, IdentDistrib (ξ i) id P ν),
  let Y := fun i η => (normalizedDisorderWeight ν β hExp (ξ i η)).val
  let Z : Ω → ℝ := fun η => ∑' i, π i * Y i η
  let q : ι → Ω → ℝ := fun i η => π i * Y i η / Z η
  let R : Ω → ℝ := fun η => ∑' i, q i η ^ 2
  (∀ᵐ η ∂P, Summable (fun i => π i * Y i η) ∧ 0 < Z η ∧
    HasSum (fun i => q i η) 1 ∧ Summable (fun i => q i η ^ 2)) ∧
  Integrable R P ∧
  Integrable (fun η => Real.log (Z η)) P ∧
  0 ≤ -(∫ η, Real.log (Z η) ∂P) ∧
  -(∫ η, Real.log (Z η) ∂P) ≤ ε + C * (∫ η, R η ∂P)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.OverlapAndLayerRemoval.Providers.weightedMean_neg_log_expectation_le_expected_overlap_on_Icc
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
