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
public import DirectedPolymer.InfiniteVolume.Providers.Support.MomentInfinite
public import DirectedPolymer.InfiniteVolume.Providers.Support.MomentFinite
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

lemma total_point_moment_ae {d : ℕ+} (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (e : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : ℕ+ × LatticeSite d → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (x : LatticeSite d)
    (hs : normalizedDisorderWeightVariance ν β e * referenceWalkCollisionGreenFunction p < 1) :
    (∑' k : ℕ+, ∑' y, ∫⁻ η,
      (normalizedPointToPointPartitionFunction p ν β e (fun i => ω i η)
        0 k.val (Nat.zero_le _) x y)^2 ∂P) =
      (1 + normalizedDisorderWeightVariance ν β e) *
        ((1 - normalizedDisorderWeightVariance ν β e * referenceWalkCollisionGreenFunction p)⁻¹ * referenceWalkCollisionGreenFunction p) := by
  obtain ⟨f,hm,hfi,hfl,he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  have h := total_point_moment p ν β e P f hm hfi hfl x hs

  refine Eq.trans ?_ h
  refine tsum_congr fun k => tsum_congr fun y => lintegral_congr_ae ?_
  filter_upwards [he] with η heη
  rw [show (fun i => ω i η) = (fun i => f i η) from funext heη]

lemma finite_time_moment_ae {d : ℕ+} (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (e : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : ℕ+ × LatticeSite d → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (x : LatticeSite d)
    (k N : ℕ) (hk : k ≤ N) :
    let ξ := fun η j => ω j η
    let Y (η : Ω) := (normalizedPointToPlanePartitionFunction p ν β e (ξ η)
      0 N (Nat.zero_le _) x)^2 *
      ∑' y, ENNReal.ofReal ((if hf :
        pointToPlanePartitionFunction p (gibbsFactor β (ξ η)) 0 N (Nat.zero_le _) x ≠ ∞ then
        polymerVisitProbability p (gibbsFactor β (ξ η)) 0 N (Nat.zero_le _) x hf
          ⟨k, Nat.zero_le _, hk⟩ y else 0) ^ 2)
    AEMeasurable Y P ∧ (∫⁻ η, Y η ∂P) = (∑' y, ∫⁻ η,
        (normalizedPointToPointPartitionFunction p ν β e (fun i => ω i η)
          0 k (Nat.zero_le _) x y)^2 ∂P) *
      (∫⁻ η, (normalizedPointToPlanePartitionFunction p ν β e (fun i => ω i η)
          0 (N-k) (Nat.zero_le _) x)^2 ∂P) := by
  obtain ⟨f,hm,hfi,hfl,he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  have h := finite_time_moment p ν β e P f hm hfi hfl x k N hk

  intro ξ Y
  let Z (η : Ω) := (normalizedPointToPlanePartitionFunction p ν β e (fun i => f i η)
      0 N (Nat.zero_le _) x)^2 *
      ∑' y, ENNReal.ofReal ((if hf :
        pointToPlanePartitionFunction p (gibbsFactor β (fun i => f i η)) 0 N (Nat.zero_le _) x ≠ ∞ then
        polymerVisitProbability p (gibbsFactor β (fun i => f i η)) 0 N (Nat.zero_le _) x hf
          ⟨k, Nat.zero_le _, hk⟩ y else 0) ^ 2)

  have hy : Y =ᵐ[P] Z := by
    filter_upwards [he] with η heη
    unfold Y Z ξ
    rw [show (fun i => ω i η) = (fun i => f i η) from funext heη]
  refine ⟨h.1.congr hy.symm, (lintegral_congr_ae hy).trans (h.2.trans ?_)⟩
  congr 1
  · refine tsum_congr fun y => lintegral_congr_ae ?_
    filter_upwards [he] with η heη
    rw [show (fun i => ω i η) = (fun i => f i η) from funext heη]
  · apply lintegral_congr_ae
    filter_upwards [he] with η heη
    rw [show (fun i => ω i η) = (fun i => f i η) from funext heη]

lemma infinite_time_moment_ae {d : ℕ+} (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (e : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
    {Ω : Type u} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : ℕ+ × LatticeSite d → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (x : LatticeSite d)
    (hs : normalizedDisorderWeightVariance ν β e * referenceWalkCollisionGreenFunction p < 1) (k : ℕ) :
    let Y (η : Ω) := (normalizedPointToPlanePartitionFunctionLowerLimit p ν β e (fun i => ω i η) x) ^ 2 *
      ∑' y, ENNReal.ofReal ((infiniteVolumePolymerTransitionProbability p ν β e
        (fun i => ω i η) 0 k (Nat.zero_le _) x y).toReal ^ 2)
    AEMeasurable Y P ∧ (∫⁻ η, Y η ∂P) = (∑' y, ∫⁻ η,
        (normalizedPointToPointPartitionFunction p ν β e (fun i => ω i η)
          0 k (Nat.zero_le _) x y)^2 ∂P) *
      (1 - normalizedDisorderWeightVariance ν β e * referenceWalkCollisionGreenFunction p)⁻¹ := by
  obtain ⟨f,hm,hfi,hfl,he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  have h := infinite_time_moment p ν β e P f hm hfi hfl x hs k

  intro Y
  let Z (η : Ω) := (normalizedPointToPlanePartitionFunctionLowerLimit p ν β e (fun i => f i η) x) ^ 2 *
      ∑' y, ENNReal.ofReal ((infiniteVolumePolymerTransitionProbability p ν β e
        (fun i => f i η) 0 k (Nat.zero_le _) x y).toReal ^ 2)

  have hy : Y =ᵐ[P] Z := by
    filter_upwards [he] with η heη
    unfold Y Z
    rw [show (fun i => ω i η) = (fun i => f i η) from funext heη]
  refine ⟨h.1.congr hy.symm, (lintegral_congr_ae hy).trans (h.2.trans ?_)⟩
  congr 1
  · refine tsum_congr fun y => lintegral_congr_ae ?_
    filter_upwards [he] with η heη
    rw [show (fun i => ω i η) = (fun i => f i η) from funext heη]

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
