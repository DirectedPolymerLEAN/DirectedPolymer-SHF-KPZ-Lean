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
public import DirectedPolymer.InfiniteVolume.Providers.Support.Limits
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

lemma meanLimit {d : ℕ+} (p : PMF (LatticeSite d))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
    (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
    (hi : iIndepFun ω P) (hl : ∀ j, IdentDistrib (ω j) id P ν)
    (x : LatticeSite d) (hw : WeakDisorder p ν β hExp P ω x) :
    let ξ := fun η j => ω j η
    let W := fun η => normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (ξ η) x
    AEMeasurable W P ∧ (∀ᵐ η ∂P, 0 < W η) ∧
      Tendsto (fun k => ∫⁻ η, ENNReal.ofReal
        |(normalizedPointToPlanePartitionFunction p ν β hExp (ξ η) 0 k (Nat.zero_le _) x).toReal -
          (W η).toReal| ∂P) atTop (𝓝 0) := by
  intro ξ W
  obtain ⟨f, hm, hfi, hfl, he⟩ := FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  have hwe : WeakDisorder p ν β hExp P f x := by
    filter_upwards [hw, he] with η h e
    rw [← show (fun j => ω j η) = fun j => f j η from funext e]
    exact h
  have hu := (disorderPhases_iff_uniformIntegrable p ν β hExp P f hm hfi hfl x).1.mp hwe
  have ht := (normalizedPointToPlanePartitionFunction_uniformIntegrable_iff
    p ν β hExp P f hm hfi hfl x).1.mp hu
  have hmL := (normalizedPointToPlanePartitionFunction_ae_tendsto_lowerLimit
    p ν β hExp P f hm hfi hfl x).1
  have hpos := (disorderPhases_iff_lowerLimit p ν β hExp P f hm hfi hfl x).1.mp hwe
  have heq : W =ᵐ[P] fun η =>
      normalizedPointToPlanePartitionFunctionLowerLimit p ν β hExp (fun j => f j η) x := by
    filter_upwards [he] with η e
    unfold W
    rw [show ξ η = fun j => f j η from funext e]
  refine ⟨hmL.aemeasurable.congr heq.symm, ?_, ht.congr' ?_⟩
  · filter_upwards [hpos, heq] with η h e
    exact h.trans_eq e.symm
  refine Eventually.of_forall fun k => ?_
  have hmK := (pointToPlane_first_moment p ν β hExp P f hm hfi hfl 0 k (Nat.zero_le _) x).1
  dsimp only
  rw [eLpNorm_one_eq_lintegral_enorm]
  all_goals try exact (hmK.ennreal_toReal.sub hmL.ennreal_toReal).aestronglyMeasurable
  apply lintegral_congr_ae
  filter_upwards [he, heq] with η e eq
  simp only [Real.enorm_eq_ofReal_abs, eq, show ξ η = fun j => f j η from funext e]

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
