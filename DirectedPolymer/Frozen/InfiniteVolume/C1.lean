-- FROZEN_ANCHOR_PREFIX_BEGIN
/- Infinite-volume polymers and full-path overlap. Approved 21 December 2026, C1. -/
module

public import DirectedPolymer.OverlapAndDowncrossing
public import DirectedPolymer.DisorderPhases
public import DirectedPolymer.FiniteVolume.Overlaps
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.MeasureTheory.Measure.Prod

public import DirectedPolymer.InfiniteVolume.NormalizedPointToPlanePartitionFunctionLowerLimitFrom
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerTransitionProbability
public import DirectedPolymer.InfiniteVolume.InfiniteVolumePolymerPrefixProbability
public import DirectedPolymer.InfiniteVolume.PolymerPrefixProbability

import DirectedPolymer.InfiniteVolume.Providers.C1

set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u
namespace DirectedPolymer
@[expose] public section



theorem weighted_expected_collision_count_tail_iSup : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  (hGreen : referenceWalkCollisionGreenFunction p < ∞)
  (hSmall : normalizedDisorderWeightVariance ν β hExp * referenceWalkCollisionGreenFunction p < 1)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν) (x : LatticeSite d),
  let ξ := fun η j => ω j η
  let v := fun (N k : ℕ+) (η : Ω) (y : LatticeSite d) =>
    if hk : k.val ≤ N.val then
      if hf : pointToPlanePartitionFunction p (gibbsFactor β (ξ η)) 0 N (Nat.zero_le _) x ≠ ∞ then
        polymerVisitProbability p (gibbsFactor β (ξ η)) 0 N (Nat.zero_le _) x hf
          ⟨k.val, Nat.zero_le _, hk⟩ y
      else 0
    else 0
  let vLimit := fun (k : ℕ+) (η : Ω) (y : LatticeSite d) =>
    (infiniteVolumePolymerTransitionProbability p ν β hExp (ξ η) 0 k (Nat.zero_le _) x y).toReal
  let late := fun (m : ℕ) (N : ℕ+) (η : Ω) =>
    ∑ k ∈ Finset.Ico m N.val, ∑' y,
      ENNReal.ofReal ((v N ⟨k+1, Nat.succ_pos k⟩ η y) ^ 2)
  let W := fun (N : ℕ+) (η : Ω) =>
    normalizedPointToPlanePartitionFunction p ν β hExp (ξ η) 0 N (Nat.zero_le _) x
  let WLimit := fun η => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (ξ η) x
  let tailMean := fun (m : ℕ) =>
    ∫⁻ η, (WLimit η)^2 * (∑' k : ℕ+, if m < k.val then
      ∑' y, ENNReal.ofReal ((vLimit k η y)^2) else 0) ∂P
  (∀ m : ℕ, (⨆ N : ℕ+, ∫⁻ η, (W N η)^2 * late m N η ∂P) = tailMean m ∧
    tailMean m = (1 - normalizedDisorderWeightVariance ν β hExp *
      referenceWalkCollisionGreenFunction p)⁻¹ *
      (∑' k : ℕ+, if m < k.val then
        ∑' y, ∫⁻ η, (normalizedPointToPointPartitionFunction p ν β hExp (ξ η)
          0 k (Nat.zero_le _) x y)^2 ∂P else 0) ∧
    tailMean m < ∞) ∧
  Tendsto tailMean atTop (𝓝 0)
) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact DirectedPolymer.Internal.InfiniteVolume.Providers.C1
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end
end DirectedPolymer
-- FROZEN_ANCHOR_SUFFIX_END
