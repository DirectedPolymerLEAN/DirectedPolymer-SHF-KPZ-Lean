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
public import DirectedPolymer.InfiniteVolume.Providers.Support.ResultC1
public import DirectedPolymer.InfiniteVolume.Providers.Support.ResultC3
public import DirectedPolymer.InfiniteVolume.Providers.Support.LateLimit
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

open MixedSecondMomentsAndOverlap.Proofs
theorem C4 : (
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
  let late := fun (m : ℕ) (N : ℕ+) (η : Ω) =>
    ∑ k ∈ Finset.Ico m N.val, ∑' y,
      ENNReal.ofReal ((v N ⟨k+1, Nat.succ_pos k⟩ η y) ^ 2)
  ∀ᵐ η ∂P, Tendsto (fun m => ⨆ N : ℕ+, late m N η) atTop (𝓝 0)
) := by
  intro d p ν hν β e hG hsmall Ω mΩ P hP ω hi hl x ξ v late
  let W (N : ℕ+) (η : Ω) := normalizedPointToPlanePartitionFunction p ν β e
    (ξ η) 0 N.val (Nat.zero_le _) x
  let w (η : Ω) := ⨅ N, W N η
  have hm : AEMeasurable w P :=
    AEMeasurable.iInf (fun N : ℕ+ => (weightFacts p ν β e P ω hi hl 0 N (Nat.zero_le _) x).1)
  have hw := weak_of_small p ν β e P ω hi hl hsmall x
  have hp : ∀ᵐ η ∂P, 0 < w η := by
    have hall := ae_all_iff.mpr (fun n => (weightFacts p ν β e P ω hi hl 0 n (Nat.zero_le _) x).2.2)
    filter_upwards [hall, hw] with η h h'
    obtain ⟨L, hL, ht⟩ := h'
    exact inf_positive _ (fun n => (h n).1) (ENNReal.ofReal_pos.mpr hL) ht
  have ha (η : Ω) : Antitone (fun m => ⨆ N : ℕ+, late m N η) := by
    intro m r hmr
    exact iSup_mono fun N => Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico_left hmr) (fun _ _ _ => bot_le)
  exact late_zero P w hm hp (fun m η => ⨆ N, late m N η) ha _
    (C1 p ν β e hG hsmall P ω hi hl x).2 (C3 p ν β e hG hsmall P ω hi hl x)

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
