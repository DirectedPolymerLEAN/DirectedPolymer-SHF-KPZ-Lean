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
public import DirectedPolymer.InfiniteVolume.Providers.Support.ResultA2
public import DirectedPolymer.PredictiveOverlapAndSecondMoments.Proofs.Ratio
public import DirectedPolymer.RandomEnvironment.Proofs.PartitionFunctionFirstMoments
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

lemma shifted_limits {d : ℕ+} (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν) :
    ∀ᵐ η ∂P, ∀ m y,
      (∀ k, pointToPlanePartitionFunction p (gibbsFactor β (fun j => ω j η))
        m (m+k) (Nat.le_add_right _ _) y ≠ ∞) ∧
      Tendsto (fun k => normalizedPointToPlanePartitionFunction p ν β hExp
        (fun j => ω j η) m (m+k) (Nat.le_add_right _ _) y) atTop
        (𝓝 (normalizedPointToPlanePartitionFunctionLowerLimitFrom p ν β hExp
          (fun j => ω j η) m y)) := by
  obtain ⟨f, hm, hfi, hfl, he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  refine ae_all_iff.mpr fun m => ae_all_iff.mpr fun y => ?_
  have hs := environmentShift_preserves_iid_law ν P f hm hfi hfl m 0
  have hc := (normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit p ν β hExp P
    (fun j η => environmentShift m 0 (fun l => f l η) j)
    hs.1 hs.2.1 hs.2.2.1 y).2.2.2
  have hfin (k : ℕ) := (pointToPlane_first_moment p ν β hExp P f hm hfi hfl m (m+k)
    (Nat.le_add_right m k) y).2.2
  filter_upwards [he, hc, ae_all_iff.mpr hfin] with η e hlim hf
  have eq : (fun j => ω j η) = fun j => f j η := funext e
  rw [eq]
  refine ⟨fun k => (PredictiveOverlapAndSecondMoments.WposFinite p ν β hExp
    (fun j => f j η) m (m+k) (Nat.le_add_right m k) y).2.mp (hf k), ?_⟩
  refine hlim.2.congr' (Eventually.of_forall fun k => ?_)
  simpa only [Nat.add_zero, zero_add] using
    (normalizedPartitionFunctions_environmentShift p ν β hExp (fun j => f j η)
      m 0 0 k (Nat.zero_le k) y 0).2

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
