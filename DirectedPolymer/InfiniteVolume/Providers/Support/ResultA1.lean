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
public import DirectedPolymer.FreeEnergy.Proofs.LogIntegrability
public import DirectedPolymer.RandomEnvironment.DisorderPhaseProofs.LimitRecursion
import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unusedVariables false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Classical ENNReal NNReal Topology
universe u v w
namespace DirectedPolymer.Internal.InfiniteVolume.Proofs
public section

theorem A1 : (
∀ {d : ℕ+} (p : PMF (LatticeSite d))
  (ν : Measure ℝ) [IsProbabilityMeasure ν] (β : ℝ)
  (hExp : Integrable (fun y : ℝ => Real.exp (β * y)) ν)
  {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (ω : (ℕ+ × LatticeSite d) → Ω → ℝ)
  (hIndep : iIndepFun ω P) (hLaw : ∀ j, IdentDistrib (ω j) id P ν),
  ∀ᵐ η ∂P,
    let ξ := fun j => ω j η
    let W := normalizedPointToPlanePartitionFunctionLowerLimitFrom p ν β hExp ξ
    ∀ (m n : ℕ) (hmn : m ≤ n) (x : LatticeSite d),
      W m x = ∑' y : LatticeSite d,
        normalizedPointToPointPartitionFunction p ν β hExp ξ m n hmn x y * W n y
) := by
  intro d p ν hν β hExp Ω mΩ P hP ω hi hl
  obtain ⟨f, hm, hfi, hfl, he⟩ :=
    FreeEnergy.exists_measurable_iid_version P ν ω hl hi
  simp only [normalizedPointToPlanePartitionFunctionLowerLimitFrom]
  refine ae_all_iff.mpr fun m => ae_all_iff.mpr fun n => ae_all_iff.mpr fun hmn =>
    ae_all_iff.mpr fun x => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hs := environmentShift_preserves_iid_law ν P f hm hfi hfl m 0
  have hr := DisorderPhases.lowerLimit_recursion p ν β hExp P
    (fun j η => environmentShift m 0 (fun l => f l η) j)
    hs.1 hs.2.1 hs.2.2.1 k x
  filter_upwards [he, hr] with η hη eq
  have he' : (fun j => ω j η) = fun j => f j η := funext hη
  rw [he']
  refine eq.symm.trans (tsum_congr fun y => ?_)
  have ha := (normalizedPartitionFunctions_environmentShift p ν β hExp
    (fun j => f j η) m 0 0 k (Nat.zero_le k) x y).1
  have hb := (environmentShift_zero_and_comp (fun j => f j η)).2 k m 0 0
  rw [Nat.add_comm k m, zero_add] at hb
  simp only [Nat.add_zero, zero_add] at ha
  rw [ha, hb]

end
end DirectedPolymer.Internal.InfiniteVolume.Proofs
