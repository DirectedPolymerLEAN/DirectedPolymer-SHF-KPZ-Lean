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
public import DirectedPolymer.InfiniteVolume.Providers.Support.MeanContinuation
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

open DisorderPhases

lemma futureError {d : ℕ+} (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (x : LatticeSite d) (n k : ℕ) :
    let ξ := fun η j => ω j η
    (∫⁻ η, ∑' y, normalizedPointToPointPartitionFunction p ν β hExp (ξ η) 0 n (Nat.zero_le _) x y *
      ENNReal.ofReal |(normalizedPointToPlanePartitionFunction p ν β hExp (ξ η) n (n+k)
        (Nat.le_add_right _ _) y).toReal -
        (normalizedPointToPlanePartitionFunctionLowerLimitFrom p ν β hExp (ξ η) n y).toReal| ∂P) =
    ∫⁻ η, ENNReal.ofReal |(normalizedPointToPlanePartitionFunction p ν β hExp
      (ξ η) 0 k (Nat.zero_le _) x).toReal -
      (normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (ξ η) x).toReal| ∂P := by
  intro ξ
  obtain ⟨f, hm, hfi, hfl, he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  let F := fun r => ENNReal.ofReal
    |(normalizedPointToPlanePartitionFunction p ν β hExp r 0 k (Nat.zero_le _) x).toReal -
      (normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp r x).toReal|
  have hF : Measurable F := by
    have hv := (normalized_partitionFunctions_measurable p ν β hExp
      (fun j => fun r : ℕ+ × LatticeSite d → ℝ => r j) 0 k (Nat.zero_le k)
      (fun j _ _ => measurable_pi_apply j) x).2
    exact (hv.ennreal_toReal.sub
      (lowerLimit_measurable_field p ν β hExp x).ennreal_toReal).norm.ennreal_ofReal
  refine Eq.trans ?_ ((meanContinuation p ν β hExp P f hm hfi hfl x n F hF).trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [he] with η e
    have eq : ξ η = fun j => f j η := funext e
    rw [eq]
    apply tsum_congr
    intro y
    let r := fun j => f j η
    have hu := (normalizedPartitionFunctions_environmentShift p ν β hExp
      r n (y-x) 0 k (Nat.zero_le _) x 0).2
    simp only [Nat.add_zero, sub_add_cancel] at hu
    have hv := lowerLimit_spatial_shift p ν β hExp (environmentShift n 0 r) (y-x) x
    rw [(environmentShift_zero_and_comp r).2, Nat.zero_add, add_zero, sub_add_cancel] at hv
    unfold F normalizedPointToPlanePartitionFunctionLowerLimitFrom
    rw [hu, hv]
  · apply lintegral_congr_ae
    filter_upwards [he] with η e
    rw [show ξ η = fun j => f j η from funext e]

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
