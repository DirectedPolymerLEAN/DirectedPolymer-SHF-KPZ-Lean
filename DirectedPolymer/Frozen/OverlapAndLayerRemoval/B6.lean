-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import DirectedPolymer.FiniteVolume.Overlaps
public import DirectedPolymer.FreeEnergy.Limits
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.PredictiveEndpointOverlap
public import Mathlib.Probability.Distributions.Gaussian.Real

public import DirectedPolymer.OverlapAndLayerRemoval.WeightWithoutTimeLayer
import DirectedPolymer.OverlapAndLayerRemoval.Providers.B6

set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v
namespace DirectedPolymer
@[expose] public section

theorem expected_log_partitionFunction_increment_le_expected_overlap_on_Icc : (
∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (b : ℝ) (hb : 0 < b)
  (hAbs : Integrable (fun r : ℝ => |r|) ν)
  (hB : Integrable (fun r : ℝ => Real.exp (b * r)) ν)
  (ε : ℝ) (hε : 0 ≤ ε)
  (hTwo : ε = 0 → Integrable (fun r : ℝ => Real.exp ((2 * b) * r)) ν),
  ∃ C : ℝ, 0 < C ∧
  ∀ β ∈ Set.Icc (0 : ℝ) b, ∃ hExp : Integrable (fun r : ℝ => Real.exp (β * r)) ν,
  ∀ {d : ℕ+} {Ω : Type u} [MeasurableSpace Ω] (p : PMF (LatticeSite d))
  (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν)
  (x : LatticeSite d) (m n : ℕ) (k : ℕ+) (hmk : m < (k : ℕ)) (hkn : (k : ℕ) ≤ n),
  let hmn := hmk.le.trans hkn
  let hPrev := Nat.le_sub_one_of_lt (hmk.trans_le hkn)
  let W : ∀ l : ℕ, m ≤ l → Ω → ℝ≥0∞ := fun l h η =>
    normalizedPointToPlanePartitionFunction p ν β hExp (fun j => ω j η) m l h x
  let U : Ω → ℝ≥0∞ := fun η =>
    pointToPlanePartitionFunction p
      (weightWithoutTimeLayer (normalizedGibbsFactor ν β hExp (fun j => ω j η)) k)
      m n hmn x
  let R : Ω → ℝ := fun η =>
    let w := gibbsFactor β (fun j => ω j η)
    if h : pointToPlanePartitionFunction p w m n hmn x ≠ ∞ then
      expectedIntervalOverlap p w m n hmn x h k k hmk.le le_rfl hkn
    else 0
  let L := ∫ η, Real.log (W n hmn η).toReal ∂P
  let Lprev := ∫ η, Real.log (W (n - 1) hPrev η).toReal ∂P
  let Ldel := ∫ η, Real.log (U η).toReal ∂P
  (∀ᵐ η ∂P, pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η))
    m n hmn x ≠ ∞) ∧
  Integrable R P ∧
  0 ≤ Lprev - L ∧ Lprev - L ≤ Ldel - L ∧ Ldel - L ≤ ε + C * (∫ η, R η ∂P)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.OverlapAndLayerRemoval.Providers.expected_log_partitionFunction_increment_le_expected_overlap_on_Icc
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
